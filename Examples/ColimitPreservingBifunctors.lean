module

import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification
import Mathlib.Order.CompleteLattice.Basic

/-!
# Concrete positive and negative witnesses for HTT Remark 5.5.3.9

We instantiate the currying isomorphism
`Fun^L(C', Fun^L(C, D)) ≅ Fun^{L, L}(C × C', D)` of
`HigherToposTheory.ColimitPreservingBifunctors` on the presentable ∞-category
`B := nerve (ULift.{1, 0} Bool)` at smallness universe `u = 0`:

1. **Presentability (`isPresentable_boolNerve`)**: `B` is a concrete presentable quasicategory
   (`IsPresentableQuasicategory.{0, 1} B`), hence admits all `0`-small colimits.
2. **Positive non-constant witness (`andBifunctor : B ⊗ B ⟶ B`, `(x, y) ↦ x && y`)**:
   - Preserves all `0`-small colimits separately in each variable (its slices at `false` are
     `constFalse` and at `true` are `𝟙 B`, both of which preserve all `0`-small colimits).
   - Non-constant (`andBifunctor (false, false) ≠ andBifunctor (true, true)`).
   - Factors through `funL.{0, 1} B B` as a non-constant small-colimit-preserving functor
     `B ⟶ funL.{0, 1} B B`, matching its vertex image under `funLCurryingIso_of_presentable`.
   - Moreover, `andBifunctor` does **not** preserve joint `0`-small colimits (failing on the
     binary coproduct `(true, false) ⊔ (false, true) = (true, true)`), illustrating why Remark
     5.5.3.9 requires *separate* rather than joint colimit preservation.
3. **Negative / boundary witness 1 (`fst B B : B ⊗ B ⟶ B`)**:
   - Preserves all `0`-small colimits in the first variable (so `curry (fst B B)` factors through
     `funL.{0, 1} B B`), yet fails in the second variable at `true` (where the right slice is
     `constTrue`, which fails to preserve the empty colimit).
   - Hence `fst B B` fails `PreservesSmallColimitsSeparately`, and its curried lift
     `B ⟶ funL.{0, 1} B B` fails `PreservesSmallColimits` and does not lie in
     `Fun^L(B, Fun^L(B, B))`.
4. **Negative / boundary witness 2 (`snd B B : B ⊗ B ⟶ B`)**:
   - Preserves all `0`-small colimits in the second variable, yet fails in the first variable at
     `true`; hence `curry (snd B B)` does not even factor through `funL.{0, 1} B B`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ColimitPreservingBifunctors
open scoped Simplicial

namespace HigherToposTheory.Examples.ColimitPreservingBifunctors

noncomputable section

/-- The walking-arrow complete lattice `Bool`, lifted to universe `1`. -/
abbrev BPoset : Type 1 := ULift.{1, 0} Bool

/-- The presentable quasicategory `nerve (ULift.{1, 0} Bool)` in `SSet.{1}`. -/
abbrev B : SSet.{1} := nerve BPoset

/-- The `false` vertex of `B`. -/
def vFalse : B _⦋0⦌ := nerveEquiv.symm (ULift.up false)

/-- The `true` vertex of `B`. -/
def vTrue : B _⦋0⦌ := nerveEquiv.symm (ULift.up true)

private theorem vFalse_ne_vTrue : vFalse ≠ vTrue := by
  intro h
  have h' := congrArg (fun x ↦ (nerveEquiv x).down) h
  simp only [vFalse, vTrue, Equiv.apply_symm_apply] at h'
  exact Bool.false_ne_true h'

private theorem boolVertex_cases (x : B _⦋0⦌) : x = vFalse ∨ x = vTrue := by
  rcases h : (nerveEquiv x).down with _ | _
  · left
    apply nerveEquiv.injective
    apply ULift.ext
    simpa [vFalse] using h
  · right
    apply nerveEquiv.injective
    apply ULift.ext
    simpa [vTrue] using h

/-! ### 1. Presentability of `B = nerve (ULift.{1, 0} Bool)` -/

theorem admitsSmallColimits_boolNerve :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} B := by
  intro K _ p
  let s : BPoset := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ B := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ B :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) BPoset).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

theorem isPresentable_boolNerve : IsPresentableQuasicategory.{0, 1} B := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} B :=
    ⟨B, small_nerve_liftedPoset Bool, inferInstance, 𝟙 _, SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} B :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT Bool Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} B Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩, admitsSmallColimits_boolNerve⟩

/-! ### 2. Small-colimit preservation for `constFalse`, `𝟙 B`, and `constTrue` -/

/-- The constant functor `B ⟶ B` at `false`. -/
def constFalse : B ⟶ B := SSet.const vFalse

/-- The constant functor `B ⟶ B` at `true`. -/
def constTrue : B ⟶ B := SSet.const vTrue

private theorem posetNerveEval_const {K : SSet.{1}} (v : B _⦋0⦌) (k : K _⦋0⦌) :
    posetNerveEval (SSet.const (X := K) v) k = nerveEquiv v :=
  rfl

theorem preservesSmallColimits_constFalse :
    PresheafAmbient.PreservesSmallColimits.{0, 1} constFalse := by
  intro K _ q _
  rw [isColimitDiagram_nerve_iff]
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ q ≫ constFalse)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ q ≫ constFalse)
      (stdSimplex.obj₀Equiv.symm 0))
  have hPoint : posetNerveEval (simplicialRightConePoint.app K ≫ q ≫ constFalse)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up false := by
    rw [constFalse, SSet.comp_const, SSet.comp_const, posetNerveEval_const, vFalse,
      Equiv.apply_symm_apply]
  rw [hPoint]
  constructor
  · rintro _ ⟨k, rfl⟩
    rw [constFalse, SSet.comp_const, SSet.comp_const, posetNerveEval_const, vFalse,
      Equiv.apply_symm_apply]
  · intro u _
    exact bot_le

theorem preservesSmallColimits_id :
    PresheafAmbient.PreservesSmallColimits.{0, 1} (𝟙 B) := by
  intro K _ q hq
  exact (congrArg (fun d : simplicialRightCone K ⟶ B ↦ IsColimitDiagram d)
    (Category.comp_id q)).mpr hq

/-- The empty simplicial set `⊥ ⊆ Δ[0]` in `SSet.{1}`, which is `0`-small. -/
private abbrev emptySSet : SSet.{1} := ↑(⊥ : (Δ[0] : SSet.{1}).Subcomplex)

private theorem small_emptySSet : FunctorToTypes.Small.{0} emptySSet :=
  fun _ ↦ small_of_injective (f := fun x : emptySSet.obj _ ↦ (False.elim x.property : PEmpty.{1}))
    (fun x ↦ False.elim x.property)

/-- The constant functor `constTrue : B ⟶ B` does NOT preserve `0`-small colimits: it sends the
initial object `false` (colimit of the empty diagram) to `true`, which is not initial in `B`. -/
theorem not_preservesSmallColimits_constTrue :
    ¬ PresheafAmbient.PreservesSmallColimits.{0, 1} constTrue := by
  intro hPres
  let : FunctorToTypes.Small.{0} emptySSet := small_emptySSet
  let p : emptySSet ⟶ B := SSet.Subcomplex.isInitialBot.to B
  let pt : (Δ[0] : SSet.{1}) ⟶ B := SSet.const vFalse
  let c : simplicialRightCone emptySSet ⟶ B :=
    (nervePosetJoinHomEquiv emptySSet (Δ[0] : SSet.{1}) BPoset).symm
      ⟨(p, pt), fun y _ ↦ False.elim y.property⟩
  have hBase : simplicialRightConeDiagram.app emptySSet ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app emptySSet ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  have hc : IsColimitDiagram c := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app emptySSet ≫ c)))
      (posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBase, hPoint]
    constructor
    · rintro _ ⟨y, _⟩
      exact False.elim y.property
    · intro u _
      rw [posetNerveEval_const, vFalse, Equiv.apply_symm_apply]
      exact bot_le
  have hPost : IsColimitDiagram (c ≫ constTrue) := hPres c hc
  rw [isColimitDiagram_nerve_iff] at hPost
  have hPtTrue : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ constTrue)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    rw [constTrue, SSet.comp_const, SSet.comp_const, posetNerveEval_const, vTrue,
      Equiv.apply_symm_apply]
  have hUB : ULift.up false ∈
      upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app emptySSet ≫
        c ≫ constTrue))) := by
    rintro _ ⟨y, _⟩
    exact False.elim y.property
  have hLe : true ≤ false := by
    have h1 : posetNerveEval (simplicialRightConePoint.app emptySSet ≫ c ≫ constTrue)
        (stdSimplex.obj₀Equiv.symm 0) ≤ ULift.up false := hPost.2 hUB
    rw [hPtTrue] at h1
    exact h1
  exact absurd hLe (by decide)

/-! ### 3. Positive non-constant witness: conjunction `andBifunctor : B ⊗ B ⟶ B` -/

/-- The meet / conjunction bifunctor `(x, y) ↦ x && y` on `B = nerve (ULift.{1, 0} Bool)`. -/
def andBifunctor : B ⊗ B ⟶ B where
  app d := TypeCat.ofHom fun xy ↦
    { obj := fun i ↦ ULift.up ((xy.1.obj i).down && (xy.2.obj i).down)
      map := fun {i j} h ↦ homOfLE (by
        have h1 : xy.1.obj i ≤ xy.1.obj j := leOfHom (xy.1.map h)
        have h2 : xy.2.obj i ≤ xy.2.obj j := leOfHom (xy.2.map h)
        have h1' : (xy.1.obj i).down ≤ (xy.1.obj j).down := h1
        have h2' : (xy.2.obj i).down ≤ (xy.2.obj j).down := h2
        change ((xy.1.obj i).down && (xy.2.obj i).down) ≤
          ((xy.1.obj j).down && (xy.2.obj j).down)
        cases h1a : (xy.1.obj i).down <;> cases h2a : (xy.2.obj i).down <;>
          cases h1b : (xy.1.obj j).down <;> cases h2b : (xy.2.obj j).down <;> simp_all)
      map_id := fun _ ↦ rfl
      map_comp := fun _ _ ↦ rfl }
  naturality _ _ _ := rfl

theorem andBifunctor_nonconstant :
    andBifunctor.app (op ⦋0⦌) (vFalse, vFalse) ≠ andBifunctor.app (op ⦋0⦌) (vTrue, vTrue) := by
  intro h
  have h' := congrArg (fun x ↦ (nerveEquiv x).down) h
  change false = true at h'
  exact Bool.false_ne_true h'

theorem sliceLeft_andBifunctor_false : sliceLeft andBifunctor vFalse = constFalse := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  change ((x.obj i).down && false) = false
  simp

theorem sliceLeft_andBifunctor_true : sliceLeft andBifunctor vTrue = 𝟙 B := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  change ((x.obj i).down && true) = (x.obj i).down
  simp

theorem sliceRight_andBifunctor_false : sliceRight andBifunctor vFalse = constFalse := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro y
  apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  change (false && (y.obj i).down) = false
  simp

theorem sliceRight_andBifunctor_true : sliceRight andBifunctor vTrue = 𝟙 B := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro y
  apply ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
  apply ULift.ext
  change (true && (y.obj i).down) = (y.obj i).down
  simp

/-- `andBifunctor` preserves all `0`-small colimits separately in each variable. -/
theorem preservesSmallColimitsSeparately_andBifunctor :
    PreservesSmallColimitsSeparately.{0, 1} andBifunctor := by
  constructor
  · intro y
    rcases boolVertex_cases y with rfl | rfl
    · rw [sliceLeft_andBifunctor_false]
      exact preservesSmallColimits_constFalse
    · rw [sliceLeft_andBifunctor_true]
      exact preservesSmallColimits_id
  · intro x
    rcases boolVertex_cases x with rfl | rfl
    · rw [sliceRight_andBifunctor_false]
      exact preservesSmallColimits_constFalse
    · rw [sliceRight_andBifunctor_true]
      exact preservesSmallColimits_id

/-- By HTT Remark 5.5.3.9 (`factors_and_preservesSmallColimits_iff_of_presentable`),
`curry andBifunctor` factors through `Fun^L(B, B)` as a non-constant `0`-small-colimit-preserving
functor `B ⟶ Fun^L(B, B)`. -/
theorem exists_nonconstant_curried_andBifunctor :
    ∃ F₀ : B ⟶ (funL.{0, 1} B B : SSet.{1}),
      F₀ ≫ (funL.{0, 1} B B).ι = curry andBifunctor ∧
      PresheafAmbient.PreservesSmallColimits.{0, 1} F₀ ∧
      F₀.app (op ⦋0⦌) vFalse ≠ F₀.app (op ⦋0⦌) vTrue := by
  obtain ⟨F₀, hEq, hPres⟩ :=
    (factors_and_preservesSmallColimits_iff_of_presentable
      isPresentable_boolNerve isPresentable_boolNerve isPresentable_boolNerve
      (curry andBifunctor)).2 (by
        rw [uncurry_curry]
        exact preservesSmallColimitsSeparately_andBifunctor)
  refine ⟨F₀, hEq, hPres, fun hConst ↦ ?_⟩
  have h1 := congrArg (fun x : (funL.{0, 1} B B : SSet.{1}) _⦋0⦌ ↦
    (functionSpaceVertexEquiv B B).symm x.val) hConst
  change (functionSpaceVertexEquiv B B).symm ((F₀ ≫ (funL.{0, 1} B B).ι).app (op ⦋0⦌) vFalse) =
    (functionSpaceVertexEquiv B B).symm ((F₀ ≫ (funL.{0, 1} B B).ι).app (op ⦋0⦌) vTrue) at h1
  rw [hEq, sliceLeft_curry, sliceLeft_curry, sliceLeft_andBifunctor_false,
    sliceLeft_andBifunctor_true] at h1
  have h2 := congrArg (fun f : B ⟶ B ↦ f.app (op ⦋0⦌) vTrue) h1
  exact vFalse_ne_vTrue h2

/-- Witness of the presentable currying isomorphism `Fun^L(B, Fun^L(B, B)) ≅ Fun^{L,L}(B × B, B)`
evaluated at `andBifunctor`. -/
theorem funLCurryingIso_bool_witness :
    ∃ x : (funL.{0, 1} B (funL.{0, 1} B B : SSet.{1}) : SSet.{1}) _⦋0⦌,
      ((funLCurryingIso_of_presentable isPresentable_boolNerve isPresentable_boolNerve
        isPresentable_boolNerve).hom.app (op ⦋0⦌) x).val =
      functionSpaceVertexEquiv (B ⊗ B) B andBifunctor := by
  obtain ⟨F₀, hEq, hPres, _⟩ := exists_nonconstant_curried_andBifunctor
  refine ⟨⟨functionSpaceVertexEquiv B _ F₀, (functionSpaceVertexEquiv_mem_funL F₀).2 hPres⟩, ?_⟩
  rw [funLCurryingIso_of_presentable,
    funLCurryingIso_hom_vertex isPresentable_boolNerve.2 F₀ hPres, hEq, uncurry_curry]

/-- The product poset `Bool × Bool`, lifted to universe `1`. -/
private abbrev BProdPoset : Type 1 := ULift.{1, 0} (Bool × Bool)

/-- Isomorphism `B ⊗ B ≅ nerve (ULift.{1, 0} (Bool × Bool))` for checking joint colimits in
`B ⊗ B`. -/
private def boolProdIsoNerveProd : B ⊗ B ≅ nerve BProdPoset :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun xy ↦
          { obj := fun i ↦ ULift.up ((xy.1.obj i).down, (xy.2.obj i).down)
            map := fun h ↦ homOfLE (by
              have h1 : xy.1.obj _ ≤ xy.1.obj _ := leOfHom (xy.1.map h)
              have h2 : xy.2.obj _ ≤ xy.2.obj _ := leOfHom (xy.2.map h)
              exact ⟨h1, h2⟩)
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun z ↦
          ({ obj := fun i ↦ ULift.up (z.obj i).down.1
             map := fun h ↦ homOfLE (by
               have hz : z.obj _ ≤ z.obj _ := leOfHom (z.map h)
               exact hz.1)
             map_id := fun _ ↦ rfl
             map_comp := fun _ _ ↦ rfl },
           { obj := fun i ↦ ULift.up (z.obj i).down.2
             map := fun h ↦ homOfLE (by
               have hz : z.obj _ ≤ z.obj _ := leOfHom (z.map h)
               exact hz.2)
             map_id := fun _ ↦ rfl
             map_comp := fun _ _ ↦ rfl })
        left_inv := fun ⟨x, y⟩ ↦ Prod.ext
          (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
          (ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _))
        right_inv := fun z ↦
          ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun _ ↦ rfl)

/-- Although `andBifunctor` preserves `0`-small colimits separately in each variable, it does NOT
preserve joint `0`-small colimits: the binary coproduct `(true, false) ⊔ (false, true) = (true, true)`
in `B ⊗ B` is sent to `(false, false)` with apex `true`. -/
theorem not_preservesSmallColimits_andBifunctor :
    ¬ PresheafAmbient.PreservesSmallColimits.{0, 1} andBifunctor := by
  intro hJoint
  let K : SSet.{1} := (Δ[0] : SSet.{1}) ⨿ (Δ[0] : SSet.{1})
  have hKSmall : FunctorToTypes.Small.{0} K := fun d ↦ by
    have hIso : K.obj d ≅ (((Δ[0] : SSet.{1}).obj d) ⊕ ((Δ[0] : SSet.{1}).obj d)) :=
      (Limits.PreservesColimitPair.iso (CategoryTheory.evaluation _ _ |>.obj d)
        (Δ[0] : SSet.{1}) (Δ[0] : SSet.{1})).symm ≪≫ Types.binaryCoproductIso _ _
    refine small_of_injective (f := fun x ↦ match hIso.hom x with
      | Sum.inl _ => (false : Bool)
      | Sum.inr _ => (true : Bool)) ?_
    intro x y h
    apply hIso.toEquiv.injective
    change hIso.hom x = hIso.hom y
    cases hx : hIso.hom x <;> cases hy : hIso.hom y <;> simp_all
    · apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
    · apply stdSimplex.objEquiv.injective
      ext i
      exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  let pProd : K ⟶ nerve BProdPoset :=
    coprod.desc
      (SSet.const (nerveEquiv.symm (ULift.up (true, false))))
      (SSet.const (nerveEquiv.symm (ULift.up (false, true))))
  let ptProd : (Δ[0] : SSet.{1}) ⟶ nerve BProdPoset :=
    SSet.const (nerveEquiv.symm (ULift.up (true, true)))
  have hLe : ∀ y z, posetNerveEval pProd y ≤ posetNerveEval ptProd z := fun y _ ↦ by
    change (posetNerveEval pProd y).down.1 ≤ true ∧ (posetNerveEval pProd y).down.2 ≤ true
    exact ⟨le_top, le_top⟩
  let cProd : simplicialRightCone K ⟶ nerve BProdPoset :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) BProdPoset).symm ⟨(pProd, ptProd), hLe⟩
  have hBaseProd : simplicialRightConeDiagram.app K ≫ cProd = pProd :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPointProd : simplicialRightConePoint.app K ≫ cProd = ptProd :=
    nervePosetJoinHomEquiv_symm_inr _
  have hcProd : IsColimitDiagram cProd := by
    rw [isColimitDiagram_nerve_iff]
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ cProd)))
      (posetNerveEval (simplicialRightConePoint.app K ≫ cProd) (stdSimplex.obj₀Equiv.symm 0))
    rw [hBaseProd, hPointProd]
    have hPt : posetNerveEval ptProd (stdSimplex.obj₀Equiv.symm 0) =
        ULift.up (true, true) := rfl
    rw [hPt]
    constructor
    · rintro _ ⟨_, rfl⟩
      exact ⟨le_top, le_top⟩
    · rintro ⟨⟨u₁, u₂⟩⟩ hu
      let y₁ : K _⦋0⦌ := (coprod.inl : (Δ[0] : SSet.{1}) ⟶ K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
      let y₂ : K _⦋0⦌ := (coprod.inr : (Δ[0] : SSet.{1}) ⟶ K).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)
      have hy₁ : posetNerveEval pProd y₁ = ULift.up (true, false) := by
        change nerveEquiv ((coprod.inl ≫ pProd).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [coprod.inl_desc]
        rfl
      have hy₂ : posetNerveEval pProd y₂ = ULift.up (false, true) := by
        change nerveEquiv ((coprod.inr ≫ pProd).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [coprod.inr_desc]
        rfl
      have h1 : ULift.up (true, false) ≤ ULift.up (u₁, u₂) := by
        rw [← hy₁]
        exact hu ⟨y₁, rfl⟩
      have h2 : ULift.up (false, true) ≤ ULift.up (u₁, u₂) := by
        rw [← hy₂]
        exact hu ⟨y₂, rfl⟩
      exact ⟨h1.1, h2.2⟩
  let c : simplicialRightCone K ⟶ B ⊗ B := cProd ≫ boolProdIsoNerveProd.inv
  let : InnerFibration boolProdIsoNerveProd.hom :=
    (innerFibration_iff _).2 (innerFibrations.of_isIso _)
  let : (B ⊗ B).Quasicategory := quasicategory_of_innerFibration boolProdIsoNerveProd.hom
  have hc : IsColimitDiagram c :=
    (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso boolProdIsoNerveProd.inv) cProd).2 hcProd
  have hPost : IsColimitDiagram (c ≫ andBifunctor) := @hJoint K hKSmall c hc
  rw [isColimitDiagram_nerve_iff] at hPost
  have hPtVal : posetNerveEval (simplicialRightConePoint.app K ≫ c ≫ andBifunctor)
      (stdSimplex.obj₀Equiv.symm 0) = ULift.up true := by
    have h1 : simplicialRightConePoint.app K ≫ c ≫ andBifunctor =
        ptProd ≫ boolProdIsoNerveProd.inv ≫ andBifunctor := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc, hPointProd, Category.assoc]
    rw [h1]
    rfl
  have hUB : ULift.up false ∈
      upperBounds (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫
        c ≫ andBifunctor))) := by
    rintro _ ⟨y, rfl⟩
    have hBaseEq : simplicialRightConeDiagram.app K ≫ c ≫ andBifunctor =
        pProd ≫ boolProdIsoNerveProd.inv ≫ andBifunctor := by
      dsimp only [c]
      rw [← Category.assoc, ← Category.assoc, hBaseProd, Category.assoc]
    rw [hBaseEq]
    have hComp : pProd ≫ boolProdIsoNerveProd.inv ≫ andBifunctor = SSet.const vFalse := by
      apply coprod.hom_ext
      · rw [coprod.inl_desc_assoc, SSet.comp_const]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
        apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      · rw [coprod.inr_desc_assoc, SSet.comp_const]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _
        apply ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    rw [hComp]
    exact le_rfl
  have hLeFalse : true ≤ false := by
    have h1 : posetNerveEval (simplicialRightConePoint.app K ≫ c ≫ andBifunctor)
        (stdSimplex.obj₀Equiv.symm 0) ≤ ULift.up false := hPost.2 hUB
    rw [hPtVal] at h1
    exact h1
  exact absurd hLeFalse (by decide)

/-! ### 4. Negative / boundary witness 1: first projection `fst B B : B ⊗ B ⟶ B` -/

theorem sliceLeft_fst (y : B _⦋0⦌) : sliceLeft (fst B B) y = 𝟙 B := by
  simp [sliceLeft]

theorem sliceRight_fst (x : B _⦋0⦌) : sliceRight (fst B B) x = SSet.const x := by
  simp [sliceRight]

/-- `fst B B` preserves `0`-small colimits in the first variable for every fixed second coordinate,
so `curry (fst B B)` factors through `Fun^L(B, B)`. -/
theorem range_curry_fst_le_funL :
    Subcomplex.range (curry (fst B B)) ≤ funL.{0, 1} B B := by
  apply (range_le_functorsPreservingColimits_iff (curry (fst B B))).2
  intro y
  rw [uncurry_curry, sliceLeft_fst]
  exact (preservesSmallColimits_iff_indexedBy.{0, 1} (𝟙 B)).1 preservesSmallColimits_id

/-- Yet `fst B B` fails to preserve `0`-small colimits in the second variable (at `vTrue`, the
right slice is `constTrue`), so it fails `PreservesSmallColimitsSeparately`. -/
theorem not_preservesSmallColimitsSeparately_fst :
    ¬ PreservesSmallColimitsSeparately.{0, 1} (fst B B) := by
  intro h
  have hTrue : PresheafAmbient.PreservesSmallColimits.{0, 1} (sliceRight (fst B B) vTrue) :=
    h.2 vTrue
  rw [sliceRight_fst] at hTrue
  exact not_preservesSmallColimits_constTrue hTrue

/-- Consequently, the lifted functor `B ⟶ Fun^L(B, B)` of `curry (fst B B)` does NOT preserve
`0`-small colimits (and hence fails to lie in `Fun^L(B, Fun^L(B, B))`). -/
theorem not_preservesSmallColimits_curry_fst_lift :
    ¬ PresheafAmbient.PreservesSmallColimits.{0, 1}
        (Subcomplex.lift (curry (fst B B)) range_curry_fst_le_funL) := by
  rw [preservesSmallColimits_funL_iff_preservesSmallColimitsSeparately.{0, 1}
    admitsSmallColimits_boolNerve, Subcomplex.lift_ι, uncurry_curry]
  exact not_preservesSmallColimitsSeparately_fst

/-! ### 5. Negative / boundary witness 2: second projection `snd B B : B ⊗ B ⟶ B` -/

theorem sliceLeft_snd (y : B _⦋0⦌) : sliceLeft (snd B B) y = SSet.const y := by
  simp [sliceLeft]

theorem sliceRight_snd (x : B _⦋0⦌) : sliceRight (snd B B) x = 𝟙 B := by
  simp [sliceRight]

/-- `snd B B` preserves `0`-small colimits in the second variable for every fixed first coordinate. -/
theorem preservesSmallColimits_sliceRight_snd (x : B _⦋0⦌) :
    PresheafAmbient.PreservesSmallColimits.{0, 1} (sliceRight (snd B B) x) := by
  rw [sliceRight_snd]
  exact preservesSmallColimits_id

/-- Yet `snd B B` fails in the first variable (at `vTrue`, the left slice is `constTrue`), so
`curry (snd B B)` does not even factor through `Fun^L(B, B)`. -/
theorem not_range_curry_snd_le_funL :
    ¬ Subcomplex.range (curry (snd B B)) ≤ funL.{0, 1} B B := by
  rw [funL, range_le_functorsPreservingColimits_iff, uncurry_curry]
  intro h
  have hTrue : PresheafAmbient.PreservesSmallColimits.{0, 1} (sliceLeft (snd B B) vTrue) :=
    (preservesSmallColimits_iff_indexedBy.{0, 1} _).2 (h vTrue)
  rw [sliceLeft_snd] at hTrue
  exact not_preservesSmallColimits_constTrue hTrue

theorem not_preservesSmallColimitsSeparately_snd :
    ¬ PreservesSmallColimitsSeparately.{0, 1} (snd B B) := by
  intro h
  have hTrue : PresheafAmbient.PreservesSmallColimits.{0, 1} (sliceLeft (snd B B) vTrue) :=
    h.1 vTrue
  rw [sliceLeft_snd] at hTrue
  exact not_preservesSmallColimits_constTrue hTrue

end

end HigherToposTheory.Examples.ColimitPreservingBifunctors
