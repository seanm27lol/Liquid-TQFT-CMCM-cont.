import RequestProject.FiniteDiagonalFrobenius
import Mathlib.LinearAlgebra.Trace

open CategoryTheory MonoidalCategory
open ModuleCat.MonoidalCategory

noncomputable section

universe universeLevel

namespace FiniteDiagonalFrobenius

variable (scalar : Type universeLevel) [CommRing scalar]
variable (label : Type universeLevel) [Fintype label] [DecidableEq label]

def diagonalClosure (action : FunObj scalar label ⟶ FunObj scalar label) :
    𝟙_ (ModuleCat scalar) ⟶ 𝟙_ (ModuleCat scalar) :=
  unit scalar label ≫ comul scalar label ≫
    (action ▷ FunObj scalar label) ≫
    (β_ (FunObj scalar label) (FunObj scalar label)).hom ≫
    mul scalar label ≫ counit scalar label

theorem diagonalClosure_eq_trace (action : FunObj scalar label ⟶ FunObj scalar label) :
    diagonalClosure scalar label action 1 =
      LinearMap.trace scalar (label → scalar) action.hom := by
  rw [LinearMap.trace_eq_matrix_trace scalar (basis scalar label)]
  change counit scalar label (mul scalar label
    ((β_ (FunObj scalar label) (FunObj scalar label)).hom
      ((action ▷ FunObj scalar label) (comul scalar label (unit scalar label 1))))) = _
  rw [unit_apply, one_smul, comul_apply]
  simp only [Pi.one_apply, one_smul, map_sum, Matrix.trace, Matrix.diag_apply]
  apply Finset.sum_congr rfl
  intro index _
  rw [ModuleCat.MonoidalCategory.whiskerRight_apply action (FunObj scalar label),
    ModuleCat.MonoidalCategory.braiding_hom_apply, mul_tmul, basis_mul_left,
    counit_apply, LinearMap.toMatrix_apply]
  simp [basis, Pi.single_apply]

theorem diagonalClosure_eq_smul_id (action : FunObj scalar label ⟶ FunObj scalar label) :
    diagonalClosure scalar label action =
      LinearMap.trace scalar (label → scalar) action.hom • 𝟙 (𝟙_ (ModuleCat scalar)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  refine (diagonalClosure_eq_trace scalar label action).trans ?_
  change LinearMap.trace scalar (label → scalar) action.hom =
    LinearMap.trace scalar (label → scalar) action.hom * 1
  rw [mul_one]

theorem diagonalClosure_cyclic (first second : FunObj scalar label ⟶ FunObj scalar label) :
    diagonalClosure scalar label (first ≫ second) =
      diagonalClosure scalar label (second ≫ first) := by
  rw [diagonalClosure_eq_smul_id, diagonalClosure_eq_smul_id]
  change LinearMap.trace scalar (label → scalar) (second.hom * first.hom) • _ =
    LinearMap.trace scalar (label → scalar) (first.hom * second.hom) • _
  rw [LinearMap.trace_mul_comm]

theorem relabel_trace (permutation : Equiv.Perm label) :
    LinearMap.trace scalar (label → scalar) (relabelHom scalar label permutation).hom =
      (Fintype.card { index // permutation index = index } : scalar) := by
  rw [LinearMap.trace_eq_matrix_trace scalar (basis scalar label),
    Matrix.trace, Fintype.card_subtype, ← Finset.sum_boole]
  apply Finset.sum_congr rfl
  intro index _
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  change ((basis scalar label).repr
    (relabelHom scalar label permutation (basis scalar label index))) index = _
  rw [relabelHom_basis]
  simp [basis, Pi.single_apply, eq_comm]

theorem relabel_closure (permutation : Equiv.Perm label) (genus : ℕ) :
    diagonalClosure scalar label
        (DijkgraafWitten.handlePower (diagonal scalar label) genus ≫
          relabelHom scalar label permutation) 1 =
      (Fintype.card { index // permutation index = index } : scalar) := by
  rw [diagonal_handlePower]
  change diagonalClosure scalar label
    (𝟙 (FunObj scalar label) ≫ relabelHom scalar label permutation) 1 = _
  rw [Category.id_comp, diagonalClosure_eq_trace, relabel_trace]

theorem relabel_closure_fixedPointFree (permutation : Equiv.Perm label)
    (noFixed : ∀ index, permutation index ≠ index) (genus : ℕ) :
    diagonalClosure scalar label
        (DijkgraafWitten.handlePower (diagonal scalar label) genus ≫
          relabelHom scalar label permutation) = 0 := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  refine (relabel_closure scalar label permutation genus).trans ?_
  change (Fintype.card { index // permutation index = index } : scalar) = 0
  simp [noFixed]

theorem identity_closure_eq_genusWord (genus : ℕ) :
    diagonalClosure scalar label (DijkgraafWitten.handlePower (diagonal scalar label) genus) =
      (diagonal scalar label).toCob2Functor.map
        (⟦DijkgraafWitten.genusWord (genus + 1)⟧ : Cob2Hom 0 0) := by
  rw [diagonal_handlePower, Z_genus_eq_smul_id, diagonalClosure_eq_smul_id]
  change LinearMap.trace scalar (label → scalar) LinearMap.id • 𝟙 (𝟙_ (ModuleCat scalar)) = _
  have identity := relabel_trace scalar label (Equiv.refl label)
  change LinearMap.trace scalar (label → scalar) LinearMap.id =
    (Fintype.card { index : label // index = index } : scalar) at identity
  rw [identity]
  simp

end FiniteDiagonalFrobenius
