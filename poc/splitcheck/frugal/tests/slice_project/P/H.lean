import P.B
namespace P
theorem h1 : triple 1 = 3 := rfl
-- `origin` is defined in P.G, which this file does not import: it must stay an auto-bound variable here
theorem h2 (h : origin = origin) : True := trivial
end P
