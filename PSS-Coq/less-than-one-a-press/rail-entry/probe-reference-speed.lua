-- Controlled US experiment. The paired original files stay unchanged on disk.
-- This script changes Mario's horizontal motion in the running emulation.
local source = debug.getinfo(1, "S").source:sub(2)
local directory = assert(source:match("^(.*[/\\])"))
local speed = assert(tonumber(os.getenv("PSS_Q4_SPEED")), "Set PSS_Q4_SPEED first")
local mario = 0x8033b170
local breakpoint, quarters
local last = -1

emu.atinput(function()
    local sample = emu.samplecount()
    if sample == last then return end
    last = sample
    if sample == 8 then
        quarters = 0
        -- Stock US perform_ground_step immediately before it forms the intended position.
        breakpoint = debugger.add_breakpoint(0x80255d98, function()
            quarters = quarters + 1
            if quarters ~= 4 then return end
            local old = memory.readfloat(mario+0x54)
            assert(math.abs(old - 333.845001) < 0.0001, "Unexpected source speed")
            local scale = speed/old
            for _, offset in ipairs({0x48, 0x50, 0x58, 0x5c}) do
                memory.writefloat(mario+offset, memory.readfloat(mario+offset)*scale)
            end
            memory.writefloat(mario+0x54, speed)
        end)
    elseif sample == 9 and breakpoint then
        debugger.remove_breakpoint(breakpoint)
    end
end)

dofile(directory.."observe-reference.lua")
