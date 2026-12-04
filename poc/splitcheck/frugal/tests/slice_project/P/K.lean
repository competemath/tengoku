-- J only opens namespaces: it is not shared state for later files, so `open Q.Deep` here must work from the
-- namespaces carried in the slice
import P.J
open Q.Deep
theorem kk : k = 7 := k_eq
namespace Q
theorem kk2 : Deep.k = 7 := rfl
end Q
open Q in
theorem kk3 : Deep.k + 0 = 7 := by simp [Deep.k]
