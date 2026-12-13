-- Read the stock US game once per recorded input sample in Mupen64-RR.
-- For reproducible geometry, surface vertices use the collision file's order.
local read32, read16 = memory.readdword, memory.readword
local readS16, readFloat = memory.readwordsigned, memory.readfloat
local m, objectPool = 0x8033b170, 0x8033d488
local out = assert(io.open(assert(os.getenv("PSS_HSG_TRACE")), "w"))
local previous, box, child = -1, 0, 0
local quarterPath = os.getenv("PSS_HSG_QUARTERS")
local quarters = quarterPath and assert(io.open(quarterPath, "w"))
local quarter, hooks = 0, {}
local function ptr(p)
    return p >= 0x80000000 and p < 0x80800000
end
local function surface(p)
    if not ptr(p) then return "" end
    local coords = {}
    for i = 0, 8 do coords[#coords+1] = readS16(p+10+2*i) end
    return table.concat(coords, ":")
end
if quarters then
    quarters:write("prior_sample,quarter,phase,x,y,z,face_yaw,forward,vx,vz,wall_surfaces\n")
end
local function quarter_event(phase, x, y, z, faces)
    quarters:write(string.format("%d,%d,%s,%.9g,%.9g,%.9g,%d,%.9g,%.9g,%.9g,%s\n",
        previous, quarter, phase, x, y, z, readS16(m+0x2e), readFloat(m+0x54),
        readFloat(m+0x48), readFloat(m+0x50), faces or ""))
    quarters:flush()
end
local function watch_quarters()
    hooks[1] = debugger.add_breakpoint(0x80255b04, function()
        quarter = quarter + 1
        quarter_event("before", readFloat(m+0x3c), readFloat(m+0x40), readFloat(m+0x44))
    end)
    hooks[2] = debugger.add_breakpoint(0x80251a9c, function()
        -- Both wall resolutions here are made by perform_ground_quarter_step.
        local sp = 0x802069e8
        local name = ({[0x80255b28]="lower", [0x80255b3c]="upper"})[read32(sp+20)]
        if not name then return end
        local faces = {}
        for i=1,math.min(read16(sp+54),4) do
            faces[i] = surface(read32(sp+52+i*4))
        end
        quarter_event(name, readFloat(sp+32), readFloat(sp+36), readFloat(sp+40), table.concat(faces,"|"))
    end)
    hooks[3] = debugger.add_breakpoint(0x80255e18, function()
        quarter_event("after", readFloat(m+0x3c), readFloat(m+0x40), readFloat(m+0x44))
    end)
end
out:write("sample,timer,level,action,previous_action,action_state,action_timer,x,y,z,vx,vy,vz,forward,slide_vx,slide_vz,face_yaw,slide_yaw,floor_y,floor,wall,camera,down,pressed,box,box_action,child,used,stars,intended_yaw,intended_mag\n")
emu.atinput(function()
    local poll = emu.samplecount()
    if previous == poll then return end
    previous = poll
    quarter = 0
    if quarters and poll == 2050 then watch_quarters() end
    if quarters and poll == 2085 then
        for _,id in ipairs(hooks) do debugger.remove_breakpoint(id) end
    end
    if poll == 0 then emu.set_speed_mode(2) end
    if child == 0 then
        for i = 0, 239 do
            local p = objectPool + 0x260*i
            if read16(p+0x74) ~= 0 then
                if box == 0 and readFloat(p+0xa0) == -6385 and readFloat(p+0xa4) == -4200 and readFloat(p+0xa8) == 5770 then box = p end
                if box ~= 0 and p ~= box and read32(p+0x68) == box and read32(p+0x188) == 0x80000 then child = p end
            end
        end
    end
    local ctl = read32(m+0x9c)
    local values = {poll, read32(0x8032d5d4), readS16(0x8032ddf8),
        string.format("%08x",read32(m+12)), string.format("%08x",read32(m+16)), read16(m+24), read16(m+26)}
    for _,off in ipairs({0x3c,0x40,0x44,0x48,0x4c,0x50,0x54,0x58,0x5c}) do values[#values+1] = string.format("%.9g", readFloat(m+off)) end
    for _,v in ipairs({readS16(m+0x2e), readS16(m+0x38), string.format("%.9g",readFloat(m+0x70)), surface(read32(m+0x68)), surface(read32(m+0x60)), read16(0x8033c848), ptr(ctl) and read16(ctl+0x10) or 0, ptr(ctl) and read16(ctl+0x12) or 0, string.format("%08x",box), box ~= 0 and read32(box+0x14c) or -1, string.format("%08x",child),string.format("%08x",read32(m+0x80)), readS16(m+0xaa), readS16(m+0x24), string.format("%.9g",readFloat(m+0x20))}) do values[#values+1] = v end
    out:write(table.concat(values,","), "\n")
    out:flush()
end)
