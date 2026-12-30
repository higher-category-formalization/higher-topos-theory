module

import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction

/-!
Take minimum in the ordinary nerve of the chain of length four. The fixed
target is 1, and the original cocone has its base arrow from 0 to 2 and its
apex at 2. The chosen exponential distinguishes the two base vertices.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev A := Fin 4
private abbrev C := nerve A

private def minimum : A × A ⥤ A where
  obj a := min a.1 a.2
  map f := homOfLE (min_le_min (leOfHom f.1) (leOfHom f.2))

private def mul : C ⊗ C ⟶ C :=
  nerveProdComparison A A ≫ nerveMap minimum

private def fixedMinimum (a : A) : A ⥤ A :=
  (show Monotone (fun b : A ↦ min b a) from fun _ _ h ↦ min_le_min h le_rfl).functor

private def implication (a b : A) : A := if a ≤ b then ⊤ else b

private theorem minimum_gc (a : A) : GaloisConnection (fun b : A ↦ min b a) (implication a) := by
  intro b c
  rw [min_le_iff]
  by_cases h : a ≤ c <;> simp [implication, h]

private def rightAdjoint (a : A) : A ⥤ A := (minimum_gc a).monotone_u.functor

private def minimumAdjunction (a : A) : fixedMinimum a ⊣ rightAdjoint a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b c ↦
        ⟨fun f ↦ homOfLE ((minimum_gc a b c).1 (leOfHom f)),
          fun f ↦ homOfLE ((minimum_gc a b c).2 (leOfHom f)),
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

private theorem ext_from_vertices {V : SSet.{0}} {f g : V ⟶ C}
    (h : ∀ v : V _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro k
  have restrict (f : V ⟶ C) :
      (f.app (op n) s).obj k =
        (f.app (op ⦋0⦌) (V.map (SimplexCategory.const ⦋0⦌ n k).op s)).obj 0 := by
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n k).op) s
    exact (congrArg (fun v : ComposableArrows A 0 ↦ v.obj 0) hf).symm
  rw [restrict f, restrict g, h]

set_option backward.isDefEq.respectTransparency false in
private theorem mul_vertex (a b : C _⦋0⦌) :
    nerveEquiv (mul.app (op ⦋0⦌) (a, b)) = min (nerveEquiv a) (nerveEquiv b) := by
  simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fixedMinimum_nerve (y : C _⦋0⦌) :
    lift (𝟙 C) (SSet.const y) ≫ mul = nerveMap (fixedMinimum (nerveEquiv y)) := by
  apply ext_from_vertices
  intro z
  have h : (lift (𝟙 C) (SSet.const y)).app (op ⦋0⦌) z = (z, y) := by
    apply Prod.ext
    · change ((lift (𝟙 C) (SSet.const y) ≫ fst C C).app (op ⦋0⦌) z) = z
      rw [lift_fst]
      rfl
    · have hc := SSet.yonedaEquiv_comp (SSet.const z : Δ[0] ⟶ C) (SSet.const y : C ⟶ C)
      rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      change ((lift (𝟙 C) (SSet.const y) ≫ snd C C).app (op ⦋0⦌) z) = y
      rw [lift_snd]
      exact hc.symm
  apply nerveEquiv.injective
  change nerveEquiv (mul.app (op ⦋0⦌) ((lift (𝟙 C) (SSet.const y)).app (op ⦋0⦌) z)) = _
  rw [h, mul_vertex]
  rfl

private def chosen : ProductAdjointFamily mul :=
  (exists_productAdjointFamily mul (fun y ↦ by
    rw [fixedMinimum_nerve]
    exact ⟨nerveMap (rightAdjoint (nerveEquiv y)),
      isQuasicategoryLeftAdjoint_nerve_poset (minimumAdjunction (nerveEquiv y))⟩)).some

private def interchange : CartesianProductInterchange mul where
  hom := fst (C ⊗ C) coherentIso ≫ mul
  source := by simp
  target := by
    simp only [lift_fst_assoc, Category.id_comp]
    apply ext_from_vertices
    rintro ⟨y, z⟩
    have hb : (β_ C C).hom.app (op ⦋0⦌) (y, z) = (z, y) := by
      apply Prod.ext
      · exact congrArg (fun (f : C ⊗ C ⟶ C) ↦ f.app (op ⦋0⦌) (y, z)) (braiding_hom_fst C C)
      · exact congrArg (fun (f : C ⊗ C ⟶ C) ↦ f.app (op ⦋0⦌) (y, z)) (braiding_hom_snd C C)
    apply nerveEquiv.injective
    change nerveEquiv (mul.app (op ⦋0⦌) (y, z)) =
      nerveEquiv (mul.app (op ⦋0⦌) ((β_ C C).hom.app (op ⦋0⦌) (y, z)))
    rw [hb, mul_vertex, mul_vertex, min_comm]

private def point (a : A) : C _⦋0⦌ := nerveEquiv.symm a

private def shape : Fin 2 ⥤ A :=
  (show Monotone (fun a : Fin 2 ↦ if a = 0 then (0 : A) else 2) from by decide).functor

private def originalCocone : Cocone shape where
  pt := 2
  ι :=
    { app := fun a ↦ homOfLE (by change (if a = 0 then (0 : A) else 2) ≤ 2; split <;> decide)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def originalCocone_isColimit : IsColimit originalCocone where
  desc s := s.ι.app 1
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private def originalDiagram := nerveCoconeDiagram originalCocone

/-- The two actual base vertices give different exponentials at the fixed
target 1. -/
example : (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 0)) ≠
    (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 2)) := by
  intro h
  have edge₀ : Nonempty (C.Edge (mul.app (op ⦋0⦌) (point 3, point 0)) (point 1)) := by
    refine ⟨nerve.homEquiv.symm (homOfLE ?_)⟩
    rw [mul_vertex]
    decide
  have edge₂ := (chosen.nonemptyEdge_iff (point 1) (point 2) (point 3)).2
    (h ▸ (chosen.nonemptyEdge_iff (point 1) (point 0) (point 3)).1 edge₀)
  obtain ⟨edge⟩ := edge₂
  have hle := leOfHom (nerve.homEquiv edge)
  rw [mul_vertex] at hle
  exact (by decide : ¬ min (3 : A) 2 ≤ 1) hle

/-- The limit is on the literal opposite of the original moving cocone. -/
example : IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ chosen.exponential (point 1)) :=
  chosen.isLimitDiagram_oppositeCocone_poset (point 1) interchange originalDiagram
    ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩)


private def moving : C.Edge (point 0) (point 2) := nerve.homEquiv.symm (homOfLE (by decide))


/-- The input to the unit on the moving arrow has the exponential at its
original target as source. -/
example : (twistedArrowSource C).app (op ⦋0⦌)
    ((chosen.symmetricUnitInput (point 1)).app (op ⦋0⦌) moving.edge) =
      (chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 2)) := by
  change ((chosen.symmetricUnitInput (point 1) ≫ twistedArrowSource C).app
    (op ⦋0⦌) moving.edge) = _
  rw [chosen.symmetricUnitInput_source]
  change (chosen.exponential (point 1)).app (op ⦋0⦌)
    ((twistedArrowTarget C).app (op ⦋0⦌) moving.edge) = _
  congr 1
  apply opObjEquiv.injective
  rw [(twistedArrow_endpoints moving).2, Equiv.apply_symm_apply]

/-- The inverse and forward transposes produce a point of the literal unit
end for this moving exponential. -/
example :
    Nonempty (Δ[0] ⟶ comparisonEnd (𝟙 C)
      (oppositeExponential (chosen.exponential (point 1)) ≫ chosen.exponential (point 1))) :=
  chosen.exists_symmetricUnitEnd (point 1) interchange
    (OriginalProductTransposition.poset chosen (point 1) _ _)
    (chosen.posetCoherentMate (point 1) _ _)
