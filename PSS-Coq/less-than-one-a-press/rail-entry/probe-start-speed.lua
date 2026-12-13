-- Set PSS_START_SPEED and PSS_RAIL_LOG, then play Kieran's US reference movie.
-- The only intervention occurs before the first saved-state gameplay update.
local source = debug.getinfo(1, "S").source:sub(2)
local directory = assert(source:match("^(.*[/\\])"))
local speed = assert(tonumber(os.getenv("PSS_START_SPEED")), "Set PSS_START_SPEED first")
local mario, applied = 0x8033b170, false

emu.atinput(function()
    if applied or emu.samplecount() ~= 0 then return end
    applied = true
    local original = memory.readfloat(mario + 0x54)
    assert(original == 342.845001220703125, "Unexpected saved-state start speed")
    local scale = speed / original
    for _, offset in ipairs({0x48, 0x50, 0x58, 0x5c}) do
        memory.writefloat(mario + offset, memory.readfloat(mario + offset) * scale)
    end
    memory.writefloat(mario + 0x54, speed)
end)

dofile(directory .. "observe-reference.lua")
