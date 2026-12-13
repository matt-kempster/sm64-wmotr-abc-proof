-- Read-only Mupen64-RR 1.5.0-8 observation of the US PSS reference replay.
-- The wall callbacks require Pure Interpreter. Numbers are N64 virtual addresses.
local output = assert(io.open(os.getenv("PSS_RAIL_LOG") or "pss-rail-reference.tsv", "w"))
local word, half, signed, float = memory.readdword, memory.readword, memory.readwordsigned, memory.readfloat
local mario, timer, cameraFlags = 0x8033b170, 0x8032d5d4, 0x8033c848
local box, child, sample = 0, 0, -1
local hooks = {}

local function xyz(address)
    return string.format("%.6f,%.6f,%.6f", float(address), float(address+4), float(address+8))
end

local function vertices(surface)
    local result = {}
    for i = 0, 8 do result[#result+1] = tostring(signed(surface+10+2*i)) end
    return table.concat(result, ",")
end

local function emit(event, detail)
    output:write(string.format("%d\t%d\t%s\t%08x\t%s\t%.6f\t%.6f\t%s\n",
        sample, word(timer), event, word(mario+12), xyz(mario+0x3c),
        float(mario+0x54), float(mario+0x70), detail))
    output:flush()
end

local function box_objects()
    if child ~= 0 then return end
    for i = 0, 239 do
        local obj = 0x8033d488 + i*0x260
        if half(obj+0x74) ~= 0 then
            if box == 0 and float(obj+0xa0) == -6385 and float(obj+0xa4) == -4200
                and float(obj+0xa8) == 5770 then
                box = obj
            elseif box ~= 0 and obj ~= box and word(obj+0x68) == box and word(obj+0x188) == 0x00080000 then
                child = obj
            end
        end
    end
end

local function watch(pc, callback)
    local id = debugger.add_breakpoint(pc, callback)
    hooks[#hooks+1] = id
end

-- Mupen64-RR exposes PC and opcode in the callback. These stack slots
-- identify the two US wrappers in this replay. Verify their callers at runtime.
local function wall_return(sp, names)
    local name = names[word(sp+20)]
    if not name then
        emit("unexpected-caller", string.format("sp=%08x ra=%08x", sp, word(sp+20)))
        return
    end
    local count, faces = half(sp+54), {}
    if count > 4 then emit("invalid-wall-count", tostring(count)); return end
    for i = 1, count do faces[i] = vertices(word(sp+52+i*4)) end
    emit(name, string.format("resolved=%s count=%d faces=%s", xyz(sp+32), count, table.concat(faces, "|")))
end

local function arm()
    watch(0x80255b04, function() emit("ground-quarter-start", "") end)
    watch(0x80255e18, function() emit("ground-quarter-return", "") end)
    watch(0x80251a9c, function()
        if sample == 8 then
            wall_return(0x802069e8, {[0x80255b28]="ground-lower", [0x80255b3c]="ground-upper"})
        end
    end)
    watch(0x80380e44, function()
        -- Other entities also call this wrapper. Select only the two Mario calls.
        local names = {[0x80253a90]="geometry-upper", [0x80253ab4]="geometry-lower"}
        local sp = 0x80206a70
        if names[word(sp+20)] then wall_return(sp, names) end
    end)
end

output:write("sample\ttimer\tevent\taction\tposition_xyz\tforward_speed\tfloor_y\tdetail\n")
emu.atinput(function()
    local current = emu.samplecount()
    if current == sample or current > 299 then return end
    sample = current
    if current == 8 then arm() end
    if current == 10 then for _, id in ipairs(hooks) do debugger.remove_breakpoint(id) end end
    box_objects()
    local controller = word(mario+0x9c)
    emit("sample", string.format("camera=%04x terrain=%d down=%04x pressed=%04x box=%08x boxAction=%d child=%08x used=%08x",
        half(cameraFlags), half(word(mario+0x90)+2), half(controller+0x10), half(controller+0x12),
        box, box == 0 and -1 or word(box+0x14c), child, word(mario+0x80)))
end)
