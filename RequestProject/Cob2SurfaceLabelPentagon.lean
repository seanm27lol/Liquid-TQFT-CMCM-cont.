import RequestProject.Cob2SurfaceCategory

/-!
# The pentagon for component labels under sequential gluing

Both routes are composites of `associatorLabelEquiv`. On the long route, `paste`
lifts the first and last associators through composition with an identity relabeling.
The lemma `routes` computes both composites on all four layers of original vertices,
including isolated closed components.
The quotient by the three interfaces maps onto the left-associated labels. Both
routes take its generators to the same right-associated labels, so the routes agree.
-/

noncomputable section

open Cob2NormalForm Cob2NormalForm.SurfaceCode

namespace Cob2NormalForm.SurfaceCode.LabelPentagon

variable {a b c d e : ℕ}
  (s : SurfaceCode a b) (t : SurfaceCode b c) (u : SurfaceCode c d) (v : SurfaceCode d e)

abbrev L {a b : ℕ} (s : SurfaceCode a b) := Fin s.ncomp

/-- Gluing can merge components, so these two maps need only be jointly surjective. -/
def west (x : L s) : L (comp s t) :=
  (compLabelEquiv s t).symm (vertexComponent s t (.inl x))

def east (y : L t) : L (comp s t) :=
  (compLabelEquiv s t).symm (vertexComponent s t (.inr y))

theorem cover (z : L (comp s t)) :
    (∃ x, west s t x = z) ∨ (∃ y, east s t y = z) := by
  obtain ⟨p, hp⟩ := Quotient.exists_rep (compLabelEquiv s t z)
  cases p with
  | inl x =>
    exact Or.inl ⟨x, (compLabelEquiv s t).symm_apply_eq.mpr hp⟩
  | inr y =>
    exact Or.inr ⟨y, (compLabelEquiv s t).symm_apply_eq.mpr hp⟩

theorem input (i : Fin a) : (comp s t).inComp i = west s t (s.inComp i) :=
  (compLabelEquiv s t).eq_symm_apply.mpr (compLabelEquiv_inComp s t i)

theorem output (i : Fin c) : (comp s t).outComp i = east s t (t.outComp i) :=
  (compLabelEquiv s t).eq_symm_apply.mpr (compLabelEquiv_outComp s t i)

theorem seam (i : Fin b) : west s t (s.outComp i) = east s t (t.inComp i) :=
  congrArg (compLabelEquiv s t).symm (edgeEnds_same_component s t i)

/- The three generator laws use the original flattened triple construction. -/

theorem first (x : L s) :
    associatorLabelEquiv s t u (west (comp s t) u (west s t x)) = west s (comp t u) x := by
  apply (compLabelEquiv s (comp t u)).injective
  apply (rightNestedComponentEquiv s t u).injective
  simp [associatorLabelEquiv, nestedComponentEquiv, west]

theorem middle (y : L t) :
    associatorLabelEquiv s t u (west (comp s t) u (east s t y)) =
      east s (comp t u) (west t u y) := by
  apply (compLabelEquiv s (comp t u)).injective
  apply (rightNestedComponentEquiv s t u).injective
  simp [associatorLabelEquiv, nestedComponentEquiv, west, east]

theorem last (z : L u) :
    associatorLabelEquiv s t u (east (comp s t) u z) = east s (comp t u) (east t u z) := by
  apply (compLabelEquiv s (comp t u)).injective
  apply (rightNestedComponentEquiv s t u).injective
  simp [associatorLabelEquiv, nestedComponentEquiv, east]

theorem assocIn (i : Fin a) :
    associatorLabelEquiv s t u ((comp (comp s t) u).inComp i) =
      (comp s (comp t u)).inComp i := by simp only [input, first]

theorem assocOut (i : Fin d) :
    associatorLabelEquiv s t u ((comp (comp s t) u).outComp i) =
      (comp s (comp t u)).outComp i := by simp only [output, last]

section Paste

variable (s' : SurfaceCode a b) (t' : SurfaceCode b c)
  (f : L s ≃ L s') (g : L t ≃ L t')
  (hf : ∀ i, f (s.outComp i) = s'.outComp i)
  (hg : ∀ i, g (t.inComp i) = t'.inComp i)

/-- Apply two specific correspondences under composition. Only seam compatibility
is needed to define the induced bijection. -/
def paste : L (comp s t) ≃ L (comp s' t') :=
  (compLabelEquiv s t).trans
    ((componentRelabel (s := s) (s' := s') (t := t) (t' := t') f g hf hg).trans
      (compLabelEquiv s' t').symm)

theorem pasteWest (x : L s) :
    paste s t s' t' f g hf hg (west s t x) = west s' t' (f x) := by
  simp [paste, west, vertexRelabel]

theorem pasteEast (y : L t) :
    paste s t s' t' f g hf hg (east s t y) = east s' t' (g y) := by
  simp [paste, east, vertexRelabel]

end Paste

/-- The route through (st)(uv). -/
def shortRoute : L (comp (comp (comp s t) u) v) ≃ L (comp s (comp t (comp u v))) :=
  (associatorLabelEquiv (comp s t) u v).trans (associatorLabelEquiv s t (comp u v))

/-- The route through (s(tu))v and s((tu)v). -/
def longRoute : L (comp (comp (comp s t) u) v) ≃ L (comp s (comp t (comp u v))) :=
  (paste (comp (comp s t) u) v (comp s (comp t u)) v
    (associatorLabelEquiv s t u) (Equiv.refl _) (assocOut s t u) (fun _ ↦ rfl)).trans
    ((associatorLabelEquiv s (comp t u) v).trans
      (paste s (comp (comp t u) v) s (comp t (comp u v))
        (Equiv.refl _) (associatorLabelEquiv t u v) (fun _ ↦ rfl) (assocIn t u v)))

/-- Before any gluing, keep every old component with its layer tag. -/
inductive Vertex where
  | one (x : L s)
  | two (y : L t)
  | three (z : L u)
  | four (w : L v)

/-- Each shared boundary index generates a relation on old vertices. -/
inductive Edge : Vertex s t u v → Vertex s t u v → Prop where
  | st (i : Fin b) : Edge (.one (s.outComp i)) (.two (t.inComp i))
  | tu (i : Fin c) : Edge (.two (t.outComp i)) (.three (u.inComp i))
  | uv (i : Fin d) : Edge (.three (u.outComp i)) (.four (v.inComp i))

abbrev Flat := Quot (Edge s t u v)

def leftLabel : Vertex s t u v → L (comp (comp (comp s t) u) v)
  | .one x => west (comp (comp s t) u) v (west (comp s t) u (west s t x))
  | .two y => west (comp (comp s t) u) v (west (comp s t) u (east s t y))
  | .three z => west (comp (comp s t) u) v (east (comp s t) u z)
  | .four w => east (comp (comp s t) u) v w

def rightLabel : Vertex s t u v → L (comp s (comp t (comp u v)))
  | .one x => west s (comp t (comp u v)) x
  | .two y => east s (comp t (comp u v)) (west t (comp u v) y)
  | .three z => east s (comp t (comp u v)) (east t (comp u v) (west u v z))
  | .four w => east s (comp t (comp u v)) (east t (comp u v) (east u v w))

def toLeft : Flat s t u v → L (comp (comp (comp s t) u) v) :=
  Quot.lift (leftLabel s t u v) (by
    intro x y h
    cases h with
    | st i => simp only [leftLabel, seam]
    | tu i => simp only [leftLabel, ← output, seam]
    | uv i => simp only [leftLabel, ← output, seam])

def toRight : Flat s t u v → L (comp s (comp t (comp u v))) :=
  Quot.lift (rightLabel s t u v) (by
    intro x y h
    cases h with
    | st i => simp only [rightLabel, ← input, ← seam]
    | tu i => simp only [rightLabel, ← input, ← seam]
    | uv i => simp only [rightLabel, ← seam])

theorem onto : Function.Surjective (toLeft s t u v) := by
  intro k
  rcases cover (comp (comp s t) u) v k with ⟨l, rfl⟩ | ⟨w, rfl⟩
  · rcases cover (comp s t) u l with ⟨m, rfl⟩ | ⟨z, rfl⟩
    · rcases cover s t m with ⟨x, rfl⟩ | ⟨y, rfl⟩
      · exact ⟨Quot.mk _ (.one x), rfl⟩
      · exact ⟨Quot.mk _ (.two y), rfl⟩
    · exact ⟨Quot.mk _ (.three z), rfl⟩
  · exact ⟨Quot.mk _ (.four w), rfl⟩

/-- Both composites send each old component to its label in the same final gluing. -/
theorem routes (q : Flat s t u v) :
    shortRoute s t u v (toLeft s t u v q) = toRight s t u v q ∧
    longRoute s t u v (toLeft s t u v q) = toRight s t u v q := by
  induction q using Quot.ind with
  | _ x =>
    change shortRoute s t u v (leftLabel s t u v x) = rightLabel s t u v x ∧
      longRoute s t u v (leftLabel s t u v x) = rightLabel s t u v x
    cases x <;>
      simp only [leftLabel, rightLabel, shortRoute, longRoute, Equiv.trans_apply, pasteWest,
        pasteEast, Equiv.refl_apply, first, middle, last, and_self]

/-- Equality in the type of equivalences, before quotienting codes by relabeling. -/
theorem labelPentagon : shortRoute s t u v = longRoute s t u v := by
  apply Equiv.ext
  intro k
  obtain ⟨q, rfl⟩ := onto s t u v k
  exact (routes s t u v q).1.trans (routes s t u v q).2.symm

/-- The relation's three obligations for a *specified* witness. -/
def Preserves {a b : ℕ} (x y : SurfaceCode a b) (f : L x ≃ L y) : Prop :=
  (∀ i, f (x.inComp i) = y.inComp i) ∧ (∀ j, f (x.outComp j) = y.outComp j) ∧
  (∀ k, y.genus (f k) = x.genus k)

theorem assocGenus (i : L (comp (comp s t) u)) :
    (comp s (comp t u)).genus (associatorLabelEquiv s t u i) =
      (comp (comp s t) u).genus i := by
  rw [comp_genus_eq_gluedGenus, comp_genus_eq_gluedGenus]
  simp only [associatorLabelEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
  exact (gluedGenus_nestedComponentEquiv s t u _).symm

theorem shortPreserves :
    Preserves (comp (comp (comp s t) u) v) (comp s (comp t (comp u v))) (shortRoute s t u v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    simp only [shortRoute, Equiv.trans_apply, assocIn]
  · intro j
    simp only [shortRoute, Equiv.trans_apply, assocOut]
  · intro k
    simp only [shortRoute, Equiv.trans_apply, assocGenus]

theorem longPreserves :
    Preserves (comp (comp (comp s t) u) v) (comp s (comp t (comp u v))) (longRoute s t u v) := by
  rw [← labelPentagon]
  exact shortPreserves s t u v

section Closed

/-- Two closed components of the same genus, with no incident boundaries. -/
def twins (g : ℕ) : SurfaceCode 0 0 where
  ncomp := 2
  inComp := Fin.elim0
  outComp := Fin.elim0
  genus := fun _ ↦ g

def unmarked (g : ℕ) : SurfaceNF 0 0 := Quotient.mk (SurfaceCode.setoid 0 0) (twins g)

theorem measurements (g : ℕ) :
    SurfaceNF.componentCount (unmarked g) = 2 ∧ SurfaceNF.totalGenus (unmarked g) = g + g := by
  refine ⟨rfl, ?_⟩
  change (∑ _ : Fin 2, g) = g + g
  simp [two_mul]

theorem anyPermutation (g : ℕ) (p : Equiv.Perm (Fin 2)) : Preserves (twins g) (twins g) p :=
  ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun _ ↦ rfl⟩

/-- A proof of the original existential relation cannot recover the image of mark zero. -/
theorem noMarkFromRel (g : ℕ) :
    ¬ ∃ d : Rel (twins g) (twins g) → Fin 2,
      ∀ p : Equiv.Perm (Fin 2), d ⟨p, anyPermutation g p⟩ = p 0 := by
  rintro ⟨d, h⟩
  have impossible : (0 : Fin 2) = 1 :=
    (h (Equiv.refl _)).symm.trans ((h (Equiv.swap 0 1)).trans (Equiv.swap_apply_left 0 1))
  exact (by decide : (0 : Fin 2) ≠ 1) impossible

end Closed

end Cob2NormalForm.SurfaceCode.LabelPentagon
