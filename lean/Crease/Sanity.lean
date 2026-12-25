/-
Checks that the hypotheses can be satisfied, and a list of the axioms used.
-/
import Crease.Pointwise
import Crease.Overhang
import Crease.Threshold

open Complex Set

namespace Crease

/-- The identity is admissible. -/
example : Admissible id where
  lip := ⟨1, LipschitzWith.id.lipschitzOnWith⟩
  det := .of_forall fun X => by
    simp [jac, d1, d2, fderiv_fst, fderiv_snd]
  far := ⟨0, fun _ _ _ => rfl⟩
  inj := ⟨∅, by simp, injOn_id _⟩

/-- The identity is a conformal map in the sense of `IsConformalMap`. -/
example : IsConformalMap id where
  diff := differentiableOn_id
  inj := injOn_id _
  bdd := fun R => ⟨R, fun _ _ h => h⟩
  infty := fun ε hε => ⟨0, fun z _ _ => by simpa using hε.le⟩

/-- The half-plane has no overhang. -/
example : NoOverhang id := by
  intro s hs w hw
  simp only [image_id, LH, mem_ofPred_eq] at hw ⊢
  simp
  linarith

end Crease

#print axioms Crease.Q_nonneg
#print axioms Crease.re_deriv_pos
#print axioms Crease.abs_arg_deriv_lt
#print axioms Crease.norm_v_le_cos
#print axioms Crease.energy_split
#print axioms Crease.eq_id_of_A_eq_zero
#print axioms Crease.stable_above
#print axioms Crease.nonneg_at
#print axioms Crease.unstable_below
