module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.ToposSpaceTensoring
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# Examples for HTT Notation 7.3.3.6 (Space tensoring & presheaf tensoring)

Non-vacuous positive and negative witnesses exercising
`HigherToposTheory.ToposSpaceTensoring`:

1. **Positive witness (`spaces` with `id`)**: On the ∞-topos `X = spaces.{u}` with the identity
   geometric morphism `p = id : spaces.{u} ⟶ spaces.{u}`, the space tensoring functor `⊗` exists,
   is unique up to equivalence, exhibits `pt ⊗ bool` as a binary product in `spaces` (both as a
   limit diagram and in the homotopy category `h(spaces)`), and preserves all small colimits
   separately in each variable.
2. **Positive witness (`⊗_C` on a non-trivial small ∞-category `C = Δ[1]`)**: On `C = Δ[1]` with
   `X = spaces.{u}`, for concrete distinct presheaves `F, G ∈ P(Δ[1])`, the induced presheaf
   tensoring `F ⊗_{Δ[1]} G` is exhibited as a binary product of `F` and `p^* ∘ G` in `P(Δ[1])`,
   extends to a functor-level tensoring cone `presheafTensoringCone`, and preserves all small
   colimits separately in each variable.
3. **Negative witness (universality of colimits is necessary)**: On the 5-element non-distributive
   diamond lattice `M3 = {⊥, a, b, c, ⊤}` with `f = id`, binary products exist so a tensoring cone
   `IsTensoringCone (𝟙 (nerve M3)) cone` exists, yet `(- ⊗ c)` fails to preserve the binary
   coproduct `a ⊔ b = ⊤` because `(a ⊓ c) ⊔ (b ⊓ c) = ⊥ ≠ c = ⊤ ⊓ c`.
4. **Negative witness (colimit preservation of `p^*` is necessary)**: On `nerve Bool` (which has
   all finite limits and universal colimits) with the constant functor `f = const true` (which
   fails to preserve the empty colimit `false`), a tensoring cone `IsTensoringCone f cone` exists,
   yet `(true ⊗ -)` fails to preserve the empty colimit.
-/

set_option backward.isDefEq.respectTransparency false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open Opposite SSet SSet.HomotopyCategory HigherToposTheory
open HigherToposTheory.SliceClassification HigherToposTheory.PresheafAmbient
open HigherToposTheory.ToposSpaceTensoring
open scoped Simplicial

namespace HigherToposTheory.Examples.ToposSpaceTensoring

/-- The 5-element non-distributive diamond lattice `M3 = {⊥, a, b, c, ⊤}`. -/
inductive M3 : Type where
  | bot
  | a
  | b
  | c
  | top

namespace M3

/-- Partial order on `M3`: `bot ≤ x ≤ top`, with `a, b, c` mutually incomparable. -/
def le (x y : M3) : Prop :=
  x = M3.bot ∨ y = M3.top ∨ x = y

instance : PartialOrder M3 where
  le := M3.le
  le_refl x := Or.inr (Or.inr rfl)
  le_trans x y z hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl
      · cases h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm x y hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rcases hyx with rfl | h | rfl
      · rfl
      · cases h
      · rfl
    · rcases hyx with h | rfl | rfl
      · cases h
      · rfl
      · rfl
    · rfl

/-- Binary meet in `M3`. -/
def inf (x y : M3) : M3 :=
  M3.casesOn x
    M3.bot
    (M3.casesOn y M3.bot M3.a M3.bot M3.bot M3.a)
    (M3.casesOn y M3.bot M3.bot M3.b M3.bot M3.b)
    (M3.casesOn y M3.bot M3.bot M3.bot M3.c M3.c)
    y

theorem inf_le_left (x y : M3) : inf x y ≤ x := by
  cases x <;> cases y <;> simp [inf, LE.le, le]

theorem inf_le_right (x y : M3) : inf x y ≤ y := by
  cases x <;> cases y <;> simp [inf, LE.le, le]

theorem le_inf {w x y : M3} (hx : w ≤ x) (hy : w ≤ y) : w ≤ inf x y := by
  cases w <;> cases x <;> cases y <;> simp_all [inf, LE.le, le]

theorem isGLB_pair (x y : M3) : IsGLB ({x, y} : Set M3) (inf x y) := by
  refine ⟨?_, ?_⟩
  · rintro z (h | h)
    · rw [h]; exact inf_le_left x y
    · rw [h]; exact inf_le_right x y
  · intro w hw
    exact le_inf (hw (Set.mem_insert x {y})) (hw (Set.mem_insert_of_mem x (Set.mem_singleton y)))

end M3

noncomputable section

/-! ### 1. Positive witness: Space tensoring on `spaces.{u}` -/

/-- The identity geometric morphism on `spaces.{u}` in every universe `u`. -/
def idGeometricMorphismSpaces : GeometricMorphism.{u, u + 1} spaces.{u} spaces.{u} where
  sourceTopos := isInfinityTopos_spaces.{u}
  targetTopos := isInfinityTopos_spaces.{u}
  pushforward := 𝟙 spaces.{u}
  inverseImage := 𝟙 spaces.{u}
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl spaces.{u})
  leftExact := isLeftExact_of_isIso (𝟙 spaces.{u})

/-- The terminal discrete space `* ∈ spaces.{u}`. -/
def ptSpace : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan PUnit.{u + 1})

/-- The two-point discrete space `Bool ∈ spaces.{u}`. -/
def boolSpace : spaces.{u} _⦋0⦌ := spaces.ofKan (discreteKan (ULift.{u} Bool))

/-- `ptSpace` and `boolSpace` are distinct vertices of `spaces.{u}`. -/
theorem ptSpace_ne_boolSpace : ptSpace.{u} ≠ boolSpace.{u} := by
  intro h
  have hKan : discreteKan PUnit.{u + 1} = discreteKan (ULift.{u} Bool) := by
    have h' := congrArg spaces.vertexEquiv h
    simpa [ptSpace, boolSpace, spaces.vertexEquiv_ofKan] using h'
  have hType : PUnit.{u + 1} = ULift.{u} Bool := by
    have h0 := congrArg (fun K : KanCat.{u} ↦ K.1 _⦋0⦌) hKan
    exact h0
  have hSub : Subsingleton (ULift.{u} Bool) := hType ▸ inferInstance
  have hEq : (ULift.up false : ULift.{u} Bool) = ULift.up true := Subsingleton.elim _ _
  exact Bool.false_ne_true (congrArg ULift.down hEq)

private theorem binaryProducts_spaces :
    ∀ d : binaryProductShape.{u + 1} ⟶ spaces.{u},
      ∃ c' : simplicialLeftCone binaryProductShape.{u + 1} ⟶ spaces.{u},
        simplicialLeftConeDiagram.app binaryProductShape.{u + 1} ≫ c' = d ∧ IsLimitDiagram c' := by
  intro d
  obtain ⟨c', hc'⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    isInfinityTopos_spaces.{u}.admitsFiniteColimits_op binaryProductShape.{u + 1} d
  exact ⟨(simplicialOvercategoryVertexEquiv d c').val,
    (simplicialOvercategoryVertexEquiv d c').property,
    (isInfinityLimit_iff_isLimitDiagram d c').1 hc'⟩

/-- On `spaces.{u}` with `p = id`, the space tensoring functor exists, is unique up to homotopy,
computes `ptSpace ⊗ boolSpace` as a binary product (both as a limit diagram and in `h(spaces)`),
and preserves small colimits separately in each variable. -/
example :
    let p := idGeometricMorphismSpaces.{u}
    let c := tensoringCone_geometricMorphism p
    let t := tensoringFunctor_geometricMorphism p
    let hc := isTensoringCone_tensoringCone_geometricMorphism p
    ptSpace.{u} ≠ boolSpace.{u} ∧
      IsLimitDiagram (c ≫ evalAtVertex (ptSpace.{u}, boolSpace.{u}) spaces.{u}) ∧
      IsHoProduct (homMk (leftProjectionEdge hc ptSpace.{u} boolSpace.{u}))
        (homMk (rightProjectionEdge hc ptSpace.{u} boolSpace.{u})) ∧
      (∀ c', IsTensoringCone p.inverseImage c' → AreHomotopic t (tensoringFunctor c')) ∧
      PreservesSmallColimits.{u} (ToposSpaceTensoring.tensorRight t boolSpace.{u}) ∧
      PreservesSmallColimits.{u} (ToposSpaceTensoring.tensorLeft t ptSpace.{u}) := by
  let p := idGeometricMorphismSpaces.{u}
  let c := tensoringCone_geometricMorphism p
  let t := tensoringFunctor_geometricMorphism p
  let hc := isTensoringCone_tensoringCone_geometricMorphism p
  refine ⟨ptSpace_ne_boolSpace,
    isLimit_eval_geometricMorphism p hc ptSpace.{u} boolSpace.{u},
    hc.isHoProduct_eval binaryProducts_spaces ptSpace.{u} boolSpace.{u},
    fun c' hc' ↦ hc.areHomotopic_tensoringFunctor hc',
    preservesSmallColimits_tensorRight_geometricMorphism p hc boolSpace.{u},
    preservesSmallColimits_tensorLeft_geometricMorphism p hc ptSpace.{u}⟩

/-! ### 2. Positive witness: Presheaf tensoring `⊗_{Δ[1]}` on `C = Δ[1]` -/

/-- The constant presheaf at `ptSpace` on `Δ[1]`. -/
def ptPresheaf : (presheaves (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)
    spaces.{u}).symm (SSet.const ptSpace.{u})

/-- The constant presheaf at `boolSpace` on `Δ[1]`. -/
def boolPresheaf : (presheaves (Δ[1] : SSet.{u})) _⦋0⦌ :=
  (functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)
    spaces.{u}).symm (SSet.const boolSpace.{u})

/-- The two presheaves `ptPresheaf` and `boolPresheaf` on `Δ[1]` are distinct. -/
theorem ptPresheaf_ne_boolPresheaf : ptPresheaf.{u} ≠ boolPresheaf.{u} := by
  intro h
  have hMap := congrArg
    (functorSimplicialSetVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op)
      spaces.{u}) h
  simp only [ptPresheaf, boolPresheaf, Equiv.apply_symm_apply] at hMap
  have hv : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op) _⦋0⦌ :=
    ULift.up (stdSimplex.obj₀Equiv.symm 0)
  have h0 := congrArg (fun φ : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op) ⟶
      spaces.{u} ↦ φ.app (op ⦋0⦌) hv) hMap
  have hConst : ∀ x : spaces.{u} _⦋0⦌,
      (SSet.const x : ((SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op) ⟶ spaces.{u}).app
        (op ⦋0⦌) hv = x := fun x ↦ by
    have hY := congrArg SSet.yonedaEquiv
      (SSet.comp_const (SSet.const hv : (Δ[0] : SSet.{u + 1}) ⟶ _) x)
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hY
  rw [hConst, hConst] at h0
  exact ptSpace_ne_boolSpace h0

/-- On `C = Δ[1]` and `X = spaces.{u}`, the induced presheaf tensoring `⊗_{Δ[1]}` satisfies the
objectwise binary product property, extends to a functor-level tensoring cone, and preserves small
colimits separately in each variable. -/
example :
    let p := idGeometricMorphismSpaces.{u}
    let c := tensoringCone_geometricMorphism p
    let A := (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op
    ptPresheaf.{u} ≠ boolPresheaf.{u} ∧
      IsLimitDiagram (presheavesTensoringProductCone (Δ[1] : SSet.{u}) c
        ptPresheaf.{u} boolPresheaf.{u}) ∧
      IsTensoringCone ((ihom A).map p.inverseImage) (presheafTensoringCone A c) ∧
      tensoringFunctor (presheafTensoringCone A c) =
        presheavesTensoring (Δ[1] : SSet.{u}) (tensoringFunctor c) ∧
      PreservesSmallColimits.{u}
        (ToposSpaceTensoring.tensorRight
          (presheavesTensoring (Δ[1] : SSet.{u}) (tensoringFunctor c))
          boolPresheaf.{u}) ∧
      PreservesSmallColimits.{u}
        (ToposSpaceTensoring.tensorLeft
          (presheavesTensoring (Δ[1] : SSet.{u}) (tensoringFunctor c))
          ptPresheaf.{u}) := by
  let p := idGeometricMorphismSpaces.{u}
  let c := tensoringCone_geometricMorphism p
  let hc := isTensoringCone_tensoringCone_geometricMorphism p
  let A := (SSet.uliftFunctor.{u + 1, u}).obj (Δ[1] : SSet.{u}).op
  refine ⟨ptPresheaf_ne_boolPresheaf,
    isLimit_presheavesTensoringProductCone_geometricMorphism (Δ[1] : SSet.{u}) p hc
      ptPresheaf.{u} boolPresheaf.{u},
    hc.isTensoringCone_presheafTensoringCone A binaryProducts_spaces,
    tensoringFunctor_presheafTensoringCone A c,
    preservesSmallColimits_presheavesTensoringRight_geometricMorphism (Δ[1] : SSet.{u}) p hc
      boolPresheaf.{u},
    preservesSmallColimits_presheavesTensoringLeft_geometricMorphism (Δ[1] : SSet.{u}) p hc
      ptPresheaf.{u}⟩

/-! ### 3. Negative witness: Universality of colimits is necessary (Diamond lattice `M3`) -/

private theorem binaryProductShape_vertex_cases (k : binaryProductShape.{0} _⦋0⦌) :
    k = (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) ∨
      k = (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0) := by
  obtain ⟨⟨j⟩, u, rfl⟩ := Limits.Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj (op ⦋0⦌))
      (coprodIsCoprod (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0}))) k
  cases j
  · left
    have hu : u = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
    subst hu
    rfl
  · right
    have hu : u = stdSimplex.obj₀Equiv.symm 0 := by
      apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
    subst hu
    rfl

private theorem posetNerveEval_const {K : SSet.{0}} {U : Type} [PartialOrder U]
    (u : U) (k : K _⦋0⦌) :
    posetNerveEval (SSet.const (nerveEquiv.symm u : (nerve U) _⦋0⦌) : K ⟶ nerve U) k = u := by
  dsimp only [posetNerveEval]
  let v : (nerve U) _⦋0⦌ := nerveEquiv.symm u
  have hY := congrArg SSet.yonedaEquiv
    (SSet.comp_const (SSet.const k : (Δ[0] : SSet.{0}) ⟶ K) v)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hY
  change nerveEquiv ((SSet.const v : K ⟶ nerve U).app (op ⦋0⦌) k) = u
  rw [hY]
  exact Equiv.apply_symm_apply nerveEquiv u

private theorem nerve_poset_binaryProducts_M3 :
    ∀ d : binaryProductShape.{0} ⟶ nerve M3,
      ∃ c' : simplicialLeftCone binaryProductShape.{0} ⟶ nerve M3,
        simplicialLeftConeDiagram.app binaryProductShape.{0} ≫ c' = d ∧ IsLimitDiagram c' := by
  intro d
  let v0 : binaryProductShape.{0} _⦋0⦌ :=
    (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let v1 : binaryProductShape.{0} _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let x : M3 := posetNerveEval d v0
  let y : M3 := posetNerveEval d v1
  let m : M3 := M3.inf x y
  let spec : { pq : ((Δ[0] : SSet.{0}) ⟶ nerve M3) × (binaryProductShape.{0} ⟶ nerve M3) //
      ∀ (k : (Δ[0] : SSet.{0}) _⦋0⦌) (l : binaryProductShape.{0} _⦋0⦌),
        posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(SSet.const (nerveEquiv.symm m : (nerve M3) _⦋0⦌), d), fun k l ↦ by
      rw [posetNerveEval_const]
      rcases binaryProductShape_vertex_cases l with rfl | rfl
      · exact M3.inf_le_left x y
      · exact M3.inf_le_right x y⟩
  let cone : simplicialJoin (Δ[0] : SSet.{0}) binaryProductShape.{0} ⟶ nerve M3 :=
    (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} M3).symm spec
  have hBase : simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone = d :=
    congrArg (fun z ↦ z.1.2)
      ((nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} M3).apply_symm_apply spec)
  have hApex : leftConeApex cone = m := by
    have hL : simplicialJoinInl (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone =
        SSet.const (nerveEquiv.symm m : (nerve M3) _⦋0⦌) :=
      congrArg (fun z ↦ z.1.1)
        ((nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} M3).apply_symm_apply spec)
    change posetNerveEval (simplicialJoinInl (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone)
      (stdSimplex.obj₀Equiv.symm 0) = m
    rw [hL, posetNerveEval_const]
  refine ⟨cone, hBase, (isLimitDiagram_nerve_iff cone).2 ?_⟩
  rw [hApex, hBase]
  have hRange : Set.range (posetNerveEval d) = {x, y} := by
    ext z
    simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨l, rfl⟩
      rcases binaryProductShape_vertex_cases l with rfl | rfl
      · left; rfl
      · right; rfl
    · rintro (rfl | rfl)
      · exact ⟨v0, rfl⟩
      · exact ⟨v1, rfl⟩
  rw [hRange]
  exact M3.isGLB_pair x y

/-- **Negative witness (universality of colimits is necessary)**: On `nerve M3` with `f = id`,
a tensoring cone `c` exists, yet `(- ⊗ M3.c)` fails to preserve binary coproducts (`a ⊔ b = ⊤`). -/
example :
    ∃ (c : simplicialLeftCone binaryProductShape.{0} ⟶
        functorSimplicialSet (nerve M3 ⊗ nerve M3) (nerve M3)),
      IsTensoringCone (𝟙 (nerve M3)) c ∧
      ¬ (∀ d : simplicialRightCone binaryProductShape.{0} ⟶ nerve M3,
          IsColimitDiagram d →
          IsColimitDiagram
            (d ≫ ToposSpaceTensoring.tensorRight (tensoringFunctor c)
              (nerveEquiv.symm M3.c : (nerve M3) _⦋0⦌))) := by
  obtain ⟨cone, hc⟩ := exists_isTensoringCone (S := nerve M3)
    nerve_poset_binaryProducts_M3 (𝟙 (nerve M3))
  let vc : (nerve M3) _⦋0⦌ := nerveEquiv.symm M3.c
  refine ⟨cone, hc, fun hPres ↦ ?_⟩
  have hEval (x : M3) :
      nerveEquiv ((ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
        (nerveEquiv.symm x : (nerve M3) _⦋0⦌)) = M3.inf x M3.c := by
    let vx : (nerve M3) _⦋0⦌ := nerveEquiv.symm x
    let q : simplicialJoin (Δ[0] : SSet.{0}) binaryProductShape.{0} ⟶ nerve M3 :=
      cone ≫ evalAtVertex (vx, vc) (nerve M3)
    have hLim : IsLimitDiagram q := hc.isLimit_eval nerve_poset_binaryProducts_M3 vx vc
    have hGLB := (isLimitDiagram_nerve_iff q).1 hLim
    have hApex : leftConeApex q =
        nerveEquiv ((ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌) vx) := by
      dsimp only [leftConeApex, q]
      congr 1
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h0 := congrArg SSet.yonedaEquiv (congrArg (· ≫ (simplicialJoinInl (Δ[0] : SSet.{0})
          binaryProductShape.{0} ≫ cone ≫ evalAtVertex (vx, vc) (nerve M3))) hconst)
      rw [Category.id_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h0
      exact h0.trans (eval_apex cone vx vc)
    have hRange : Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0})
        binaryProductShape.{0} ≫ q)) = {x, M3.c} := by
      let v0 : binaryProductShape.{0} _⦋0⦌ :=
        (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)
      let v1 : binaryProductShape.{0} _⦋0⦌ :=
        (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)
      have hv0 : posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) v0 =
          x := by
        have hInl : (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) = SSet.const vx :=
          hc.eval_diagram_inl vx vc
        have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve M3 ↦
            posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0)) hInl
        rw [posetNerveEval_const] at hY
        exact hY
      have hv1 : posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) v1 =
          M3.c := by
        have hInr : (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) = SSet.const vc :=
          hc.eval_diagram_inr vx vc
        have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve M3 ↦
            posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0)) hInr
        rw [posetNerveEval_const] at hY
        exact hY
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨l, rfl⟩
        rcases binaryProductShape_vertex_cases l with rfl | rfl
        · left; exact hv0
        · right; exact hv1
      · rintro (rfl | rfl)
        · exact ⟨v0, hv0⟩
        · exact ⟨v1, hv1⟩
    rw [hApex, hRange] at hGLB
    exact hGLB.unique (M3.isGLB_pair x M3.c)
  -- Binary coproduct diagram `a ⊔ b = top` in `nerve M3`.
  let baseAB : binaryProductShape.{0} ⟶ nerve M3 :=
    coprod.desc (SSet.const (nerveEquiv.symm M3.a : (nerve M3) _⦋0⦌))
      (SSet.const (nerveEquiv.symm M3.b : (nerve M3) _⦋0⦌))
  let colimSpec : { pq : (binaryProductShape.{0} ⟶ nerve M3) × ((Δ[0] : SSet.{0}) ⟶ nerve M3) //
      ∀ (k : binaryProductShape.{0} _⦋0⦌) (l : (Δ[0] : SSet.{0}) _⦋0⦌),
        posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(baseAB, SSet.const (nerveEquiv.symm M3.top : (nerve M3) _⦋0⦌)), fun _ _ ↦ by
      rw [posetNerveEval_const]
      exact Or.inr (Or.inl rfl)⟩
  let colimAB : simplicialJoin binaryProductShape.{0} (Δ[0] : SSet.{0}) ⟶ nerve M3 :=
    (nervePosetJoinHomEquiv binaryProductShape.{0} (Δ[0] : SSet.{0}) M3).symm colimSpec
  have hBaseAB : simplicialJoinInl binaryProductShape.{0} (Δ[0] : SSet.{0}) ≫ colimAB = baseAB :=
    congrArg (fun z ↦ z.1.1)
      ((nervePosetJoinHomEquiv binaryProductShape.{0} (Δ[0] : SSet.{0}) M3).apply_symm_apply colimSpec)
  have hApexAB : rightConeApex colimAB = M3.top := by
    have hR : simplicialJoinInr binaryProductShape.{0} (Δ[0] : SSet.{0}) ≫ colimAB =
        SSet.const (nerveEquiv.symm M3.top : (nerve M3) _⦋0⦌) :=
      congrArg (fun z ↦ z.1.2)
        ((nervePosetJoinHomEquiv binaryProductShape.{0} (Δ[0] : SSet.{0}) M3).apply_symm_apply colimSpec)
    change posetNerveEval (simplicialJoinInr binaryProductShape.{0} (Δ[0] : SSet.{0}) ≫ colimAB)
      (stdSimplex.obj₀Equiv.symm 0) = M3.top
    rw [hR, posetNerveEval_const]
  have hAB_inl : posetNerveEval baseAB
      ((coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = M3.a := by
    have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve M3 ↦
        posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0))
      (coprod.inl_desc (SSet.const (nerveEquiv.symm M3.a : (nerve M3) _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ nerve M3)
        (SSet.const (nerveEquiv.symm M3.b : (nerve M3) _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ nerve M3))
    rw [posetNerveEval_const] at hY
    exact hY
  have hAB_inr : posetNerveEval baseAB
      ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = M3.b := by
    have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve M3 ↦
        posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0))
      (coprod.inr_desc (SSet.const (nerveEquiv.symm M3.a : (nerve M3) _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ nerve M3)
        (SSet.const (nerveEquiv.symm M3.b : (nerve M3) _⦋0⦌) : (Δ[0] : SSet.{0}) ⟶ nerve M3))
    rw [posetNerveEval_const] at hY
    exact hY
  have hColimAB : IsColimitDiagram colimAB := by
    rw [isColimitDiagram_nerve_iff, hBaseAB, hApexAB]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨_, rfl⟩
      exact Or.inr (Or.inl rfl)
    · intro w hw
      have ha : M3.a ≤ w := hw ⟨_, hAB_inl⟩
      have hb : M3.b ≤ w := hw ⟨_, hAB_inr⟩
      cases w <;> simp_all [LE.le, M3.le]
  let post : simplicialJoin binaryProductShape.{0} (Δ[0] : SSet.{0}) ⟶ nerve M3 :=
    colimAB ≫ ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc
  have hLUB := (isColimitDiagram_nerve_iff post).1 (hPres colimAB hColimAB)
  have hUpperBot : M3.bot ∈ upperBounds
      (Set.range (posetNerveEval (simplicialJoinInl binaryProductShape.{0} (Δ[0] : SSet.{0}) ≫
        post))) := by
    rintro z ⟨l, rfl⟩
    dsimp only [posetNerveEval, post]
    have hl : (simplicialJoinInl binaryProductShape.{0} (Δ[0] : SSet.{0}) ≫
        colimAB ≫ ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌) l =
        (ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
          (nerveEquiv.symm (posetNerveEval baseAB l) : (nerve M3) _⦋0⦌) := by
      rw [← Category.assoc, hBaseAB]
      change (ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
          (baseAB.app (op ⦋0⦌) l) = _
      congr 1
      exact (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [hl, hEval]
    rcases binaryProductShape_vertex_cases l with rfl | rfl
    · rw [hAB_inl]; exact le_rfl
    · rw [hAB_inr]; exact le_rfl
  have hLeBot : rightConeApex post ≤ M3.bot := hLUB.2 hUpperBot
  have hApexPost : rightConeApex post = M3.c := by
    dsimp only [rightConeApex, post]
    have hv : (colimAB ≫ ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
        ((simplicialJoinInr binaryProductShape.{0} (Δ[0] : SSet.{0})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) =
        (ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
          (nerveEquiv.symm M3.top : (nerve M3) _⦋0⦌) := by
      change (ToposSpaceTensoring.tensorRight (tensoringFunctor cone) vc).app (op ⦋0⦌)
          (colimAB.app (op ⦋0⦌) ((simplicialJoinInr binaryProductShape.{0} (Δ[0] : SSet.{0})).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
      congr 1
      rw [← hApexAB]
      exact (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [hv, hEval]
    rfl
  rw [hApexPost] at hLeBot
  rcases hLeBot with h | h | h <;> cases h

/-! ### 4. Negative witness: Colimit preservation of `p^*` is necessary (`nerve Bool`, `f = const true`) -/

/-- The empty simplicial set in universe `0`. -/
abbrev EmptySSet : SSet.{0} := (Functor.const SimplexCategoryᵒᵖ).obj PEmpty

private theorem bool_and_le_left (a b : Bool) : (a && b) ≤ a := by
  cases a <;> cases b <;> decide

private theorem bool_and_le_right (a b : Bool) : (a && b) ≤ b := by
  cases a <;> cases b <;> decide

private theorem bool_le_and {w a b : Bool} (ha : w ≤ a) (hb : w ≤ b) : w ≤ (a && b) := by
  cases w <;> cases a <;> cases b <;> simp_all

private theorem nerve_poset_binaryProducts_Bool :
    ∀ d : binaryProductShape.{0} ⟶ nerve Bool,
      ∃ c' : simplicialLeftCone binaryProductShape.{0} ⟶ nerve Bool,
        simplicialLeftConeDiagram.app binaryProductShape.{0} ≫ c' = d ∧ IsLimitDiagram c' := by
  intro d
  let v0 : binaryProductShape.{0} _⦋0⦌ :=
    (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let v1 : binaryProductShape.{0} _⦋0⦌ :=
    (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)
  let x : Bool := posetNerveEval d v0
  let y : Bool := posetNerveEval d v1
  let m : Bool := x && y
  let spec : { pq : ((Δ[0] : SSet.{0}) ⟶ nerve Bool) × (binaryProductShape.{0} ⟶ nerve Bool) //
      ∀ (k : (Δ[0] : SSet.{0}) _⦋0⦌) (l : binaryProductShape.{0} _⦋0⦌),
        posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(SSet.const (nerveEquiv.symm m : (nerve Bool) _⦋0⦌), d), fun k l ↦ by
      rw [posetNerveEval_const]
      rcases binaryProductShape_vertex_cases l with rfl | rfl
      · exact bool_and_le_left x y
      · exact bool_and_le_right x y⟩
  let cone : simplicialJoin (Δ[0] : SSet.{0}) binaryProductShape.{0} ⟶ nerve Bool :=
    (nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} Bool).symm spec
  have hBase : simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone = d :=
    congrArg (fun z ↦ z.1.2)
      ((nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} Bool).apply_symm_apply spec)
  have hApex : leftConeApex cone = m := by
    have hL : simplicialJoinInl (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone =
        SSet.const (nerveEquiv.symm m : (nerve Bool) _⦋0⦌) :=
      congrArg (fun z ↦ z.1.1)
        ((nervePosetJoinHomEquiv (Δ[0] : SSet.{0}) binaryProductShape.{0} Bool).apply_symm_apply spec)
    change posetNerveEval (simplicialJoinInl (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ cone)
      (stdSimplex.obj₀Equiv.symm 0) = m
    rw [hL, posetNerveEval_const]
  refine ⟨cone, hBase, (isLimitDiagram_nerve_iff cone).2 ?_⟩
  rw [hApex, hBase]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨l, rfl⟩
    rcases binaryProductShape_vertex_cases l with rfl | rfl
    · exact bool_and_le_left x y
    · exact bool_and_le_right x y
  · intro w hw
    exact bool_le_and (hw ⟨v0, rfl⟩) (hw ⟨v1, rfl⟩)

/-- **Negative witness (colimit preservation of `p^*` is necessary)**: On `nerve Bool` with the
constant functor `f = const true` (which fails to preserve the empty colimit `false`), a tensoring
cone `c` exists, yet `(true ⊗ -)` fails to preserve the empty colimit. -/
example :
    ∃ (c : simplicialLeftCone binaryProductShape.{0} ⟶
        functorSimplicialSet (nerve Bool ⊗ nerve Bool) (nerve Bool)),
      IsTensoringCone (SSet.const (nerveEquiv.symm true : (nerve Bool) _⦋0⦌) :
        nerve Bool ⟶ nerve Bool) c ∧
      ¬ (∀ d : simplicialRightCone EmptySSet ⟶ nerve Bool,
          IsColimitDiagram d →
          IsColimitDiagram
            (d ≫ ToposSpaceTensoring.tensorLeft (tensoringFunctor c)
              (nerveEquiv.symm true : (nerve Bool) _⦋0⦌))) := by
  let vtrue : (nerve Bool) _⦋0⦌ := nerveEquiv.symm true
  let vfalse : (nerve Bool) _⦋0⦌ := nerveEquiv.symm false
  let f : nerve Bool ⟶ nerve Bool := SSet.const vtrue
  obtain ⟨cone, hc⟩ := exists_isTensoringCone nerve_poset_binaryProducts_Bool f
  refine ⟨cone, hc, fun hPres ↦ ?_⟩
  -- `(true ⊗ false)` is the binary product of `true` and `f(false) = true`, so it equals `true`.
  have hEvalFalse :
      nerveEquiv ((ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue).app (op ⦋0⦌)
        vfalse) = true := by
    let q : simplicialJoin (Δ[0] : SSet.{0}) binaryProductShape.{0} ⟶ nerve Bool :=
      cone ≫ evalAtVertex (vtrue, vfalse) (nerve Bool)
    have hLim : IsLimitDiagram q := hc.isLimit_eval nerve_poset_binaryProducts_Bool vtrue vfalse
    have hGLB := (isLimitDiagram_nerve_iff q).1 hLim
    have hTrueLB : true ∈ lowerBounds
        (Set.range (posetNerveEval (simplicialJoinInr (Δ[0] : SSet.{0})
          binaryProductShape.{0} ≫ q))) := by
      rintro z ⟨l, rfl⟩
      rcases binaryProductShape_vertex_cases l with rfl | rfl
      · have hInl : (coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) = SSet.const vtrue :=
          hc.eval_diagram_inl vtrue vfalse
        have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve Bool ↦
            posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0)) hInl
        rw [posetNerveEval_const] at hY
        change true ≤ posetNerveEval ((coprod.inl : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q))
            (stdSimplex.obj₀Equiv.symm 0)
        rw [hY]
      · have hInr : (coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q) =
            SSet.const (f.app (op ⦋0⦌) vfalse) :=
          hc.eval_diagram_inr vtrue vfalse
        have hf : f.app (op ⦋0⦌) vfalse = vtrue := by
          have hY := congrArg SSet.yonedaEquiv
            (SSet.comp_const (SSet.const vfalse : (Δ[0] : SSet.{0}) ⟶ nerve Bool) vtrue)
          simpa only [f, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using hY
        rw [hf] at hInr
        have hY := congrArg (fun φ : (Δ[0] : SSet.{0}) ⟶ nerve Bool ↦
            posetNerveEval φ (stdSimplex.obj₀Equiv.symm 0)) hInr
        rw [posetNerveEval_const] at hY
        change true ≤ posetNerveEval ((coprod.inr : (Δ[0] : SSet.{0}) ⟶ binaryProductShape.{0}) ≫
            (simplicialJoinInr (Δ[0] : SSet.{0}) binaryProductShape.{0} ≫ q))
            (stdSimplex.obj₀Equiv.symm 0)
        rw [hY]
    have hGe : true ≤ leftConeApex q := hGLB.2 hTrueLB
    have hApex : leftConeApex q =
        nerveEquiv ((ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue).app (op ⦋0⦌)
          vfalse) := by
      dsimp only [leftConeApex, q]
      congr 1
      have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{0}) ⟶ Δ[0]) = 𝟙 _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h0 := congrArg SSet.yonedaEquiv (congrArg (· ≫ (simplicialJoinInl (Δ[0] : SSet.{0})
          binaryProductShape.{0} ≫ cone ≫ evalAtVertex (vtrue, vfalse) (nerve Bool))) hconst)
      rw [Category.id_comp, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h0
      exact h0.trans (eval_apex cone vtrue vfalse)
    rw [hApex] at hGe
    exact Bool.eq_true_of_true_le hGe
  -- Build the empty colimit diagram with apex `false` in `nerve Bool`.
  let emptyMap : EmptySSet ⟶ nerve Bool :=
    { app := fun _ ↦ TypeCat.ofHom PEmpty.elim
      naturality := fun _ _ _ ↦ by ext x; exact PEmpty.elim x }
  let emptySpec : { pq : (EmptySSet ⟶ nerve Bool) × ((Δ[0] : SSet.{0}) ⟶ nerve Bool) //
      ∀ (k : EmptySSet _⦋0⦌) (l : (Δ[0] : SSet.{0}) _⦋0⦌),
        posetNerveEval pq.1 k ≤ posetNerveEval pq.2 l } :=
    ⟨(emptyMap, SSet.const vfalse), fun k _ ↦ PEmpty.elim k⟩
  let emptyColim : simplicialJoin EmptySSet (Δ[0] : SSet.{0}) ⟶ nerve Bool :=
    (nervePosetJoinHomEquiv EmptySSet (Δ[0] : SSet.{0}) Bool).symm emptySpec
  have hApexFalse : rightConeApex emptyColim = false := by
    have hR : simplicialJoinInr EmptySSet (Δ[0] : SSet.{0}) ≫ emptyColim = SSet.const vfalse :=
      congrArg (fun z ↦ z.1.2)
        ((nervePosetJoinHomEquiv EmptySSet (Δ[0] : SSet.{0}) Bool).apply_symm_apply emptySpec)
    change posetNerveEval (simplicialJoinInr EmptySSet (Δ[0] : SSet.{0}) ≫ emptyColim)
      (stdSimplex.obj₀Equiv.symm 0) = false
    rw [hR, posetNerveEval_const]
  have hEmptyColim : IsColimitDiagram emptyColim := by
    rw [isColimitDiagram_nerve_iff, hApexFalse]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact PEmpty.elim k
    · intro w _
      cases w <;> decide
  let post : simplicialJoin EmptySSet (Δ[0] : SSet.{0}) ⟶ nerve Bool :=
    emptyColim ≫ ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue
  have hLUB := (isColimitDiagram_nerve_iff post).1 (hPres emptyColim hEmptyColim)
  have hLeFalse : rightConeApex post ≤ false :=
    hLUB.2 (by rintro _ ⟨k, rfl⟩; exact PEmpty.elim k)
  have hApexTrue : rightConeApex post = true := by
    dsimp only [rightConeApex, post]
    have hv : (emptyColim ≫ ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue).app
        (op ⦋0⦌) ((simplicialJoinInr EmptySSet (Δ[0] : SSet.{0})).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)) =
        (ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue).app (op ⦋0⦌) vfalse := by
      change (ToposSpaceTensoring.tensorLeft (tensoringFunctor cone) vtrue).app (op ⦋0⦌)
          (emptyColim.app (op ⦋0⦌) ((simplicialJoinInr EmptySSet (Δ[0] : SSet.{0})).app
            (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) = _
      congr 1
      dsimp only [vfalse]
      rw [← hApexFalse]
      exact (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [hv, hEvalFalse]
  rw [hApexTrue] at hLeFalse
  exact Bool.false_ne_true (Bool.eq_true_of_true_le hLeFalse)

end

end HigherToposTheory.Examples.ToposSpaceTensoring
