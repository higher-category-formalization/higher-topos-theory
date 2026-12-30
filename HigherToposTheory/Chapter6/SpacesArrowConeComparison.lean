module

public import HigherToposTheory.Chapter6.SpacesArrowExactnessModel
import HigherToposTheory.Chapter2.LeftAnodynePrism
import HigherToposTheory.Chapter2.LeftAnodyneProducts
import HigherToposTheory.Chapter4.SectionSpaceGluing
import HigherToposTheory.Chapter6.FibrewiseComponents
import HigherToposTheory.Chapter6.SpacesSliceChart
import all HigherToposTheory.Chapter6.ArrowShapeLimits
import all HigherToposTheory.Chapter6.RelativeHomotopySequenceConstruction
import all HigherToposTheory.Chapter6.SpacesArrowShapeModel
import all HigherToposTheory.Chapter6.SpacesArrowExactnessModel

/-!
# Cone-to-strict-Kan `π₀` equivalence and `0`-truncation fibrewise invariance

This module completes the fibrewise `π₀` dictionary in `spaces.{u}` between native arrow-shape
limit cones (`EdgeLimitCone`) and the strict Kan models (`strictArrowOver`):

1. **`fibration_strictArrowOver_arrowShapeZero`**: for any Kan fibration `p : X ⟶ Y` between Kan
   complexes and any shape map `i : A ⟶ B`, the evaluation map
   `strictArrowOver p (arrowShapeZero i) (SSet.const a₀)` is a Kan fibration.
2. **`coneFiberπ₀Equiv`**: for `p : X ⟶ Y` (`[Fibration p.hom]`),
   `E : ArrowFiberEquivalence (spacesEdgeOfHom p)`, and any `Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)`,
   a canonical bijection
   `π₀ (pointSliceFiber (Q.eval v₀ hv₀) b) ≃ π₀ (kanFiber (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)) (b ≫ baseSectionsToLiftedXMap p E))`.
3. **`coneFiberπ₀Equiv_res`**: naturality of `coneFiberπ₀Equiv` with respect to every restriction
   `EdgeLimitCone.res Q Q' (arrowShapeMap u v w)` ↔ `strictArrowOverMap`.
4. **`coneFiberπ₀Equiv_basePoint`**: compatibility of `coneFiberπ₀Equiv` with the cone basepoint
   `Q.basePointEdge` ↔ `strictArrowPoint`.
5. **`fiberπ₀Map_bijective_of_isLocalizationMorphism_zero`**: every `0`-truncation in
   `pointSlice spaces.{u} (spaces.ofKan X)` induces a bijection on `π₀` of every fibre.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra Opposite SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd whiskerLeft_fst whiskerLeft_snd
  whiskerRight_fst whiskerRight_snd)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.RelativeHomotopySequence

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance kanQuillenModelCategory_coneComp : ModelCategory SSet.{v} := kanQuillenModelCategory

/-! ### Section 1: Fibration of `strictArrowOver p (arrowShapeZero i)` and left-anodyne join helpers -/

section Helpers

private theorem fibration_pre_of_mono {A B Z : SSet.{v}} [Z.KanComplex] (j : A ⟶ B) [Mono j] :
    Fibration ((MonoidalClosed.pre j).app Z) := by
  let tZ : Z ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from Z
  have htZ : leftFibrations tZ :=
    (kanFibrations_eq_left_inf_right.le _ ((fibration_iff _).1 fibration_from_terminal)).1
  let gB : B ⟶ (Δ[0] : SSet.{v}) := stdSimplex.isTerminalObj₀.from B
  let : Fibration (sectionSpaceRestriction j tZ gB) :=
    fibration_sectionSpaceRestriction_left htZ j gB
  have hIsoPt : ∀ {K : SSet.{v}} (g : K ⟶ (Δ[0] : SSet.{v})),
      IsIso (functionSpaceDiagramPoint g) := fun {K} g ↦ by
    have hEq : functionSpaceDiagramPoint g =
        (stdSimplex.isTerminalObj₀.uniqueUpToIso (isTerminal_ihom_point K)).hom :=
      (isTerminal_ihom_point K).hom_ext _ _
    rw [hEq]; infer_instance
  let : IsIso (functionSpaceDiagramPoint gB) := hIsoPt gB
  let : IsIso (functionSpaceDiagramPoint (j ≫ gB)) := hIsoPt (j ≫ gB)
  let : IsIso (pullback.fst ((ihom B).map tZ) (functionSpaceDiagramPoint gB)) := inferInstance
  let : IsIso (pullback.fst ((ihom A).map tZ) (functionSpaceDiagramPoint (j ≫ gB))) := inferInstance
  have hNat : sectionSpaceRestriction j tZ gB ≫
      pullback.fst ((ihom A).map tZ) (functionSpaceDiagramPoint (j ≫ gB)) =
      pullback.fst ((ihom B).map tZ) (functionSpaceDiagramPoint gB) ≫
      (MonoidalClosed.pre j).app Z :=
    pullback.lift_fst _ _ _
  have hEq : (MonoidalClosed.pre j).app Z =
      inv (pullback.fst ((ihom B).map tZ) (functionSpaceDiagramPoint gB)) ≫
      sectionSpaceRestriction j tZ gB ≫
      pullback.fst ((ihom A).map tZ) (functionSpaceDiagramPoint (j ≫ gB)) := by
    rw [hNat, IsIso.inv_hom_id_assoc]
  rw [hEq]
  let : Fibration (inv (pullback.fst ((ihom B).map tZ) (functionSpaceDiagramPoint gB))) :=
    (fibration_iff _).2 ((fibrations _).of_isIso _)
  let : Fibration (pullback.fst ((ihom A).map tZ) (functionSpaceDiagramPoint (j ≫ gB))) :=
    (fibration_iff _).2 ((fibrations _).of_isIso _)
  exact inferInstance

theorem mono_arrowShapeZero {A B : SSet.{v}} (i : A ⟶ B) : Mono (arrowShapeZero i) := by
  constructor
  intro T f g h
  exact (isPullback_arrowShapeZero i).hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- For any Kan fibration `p : X ⟶ Y` between Kan complexes and ANY `i : A ⟶ B`, the evaluation
`strictArrowOver p (arrowShapeZero i) (SSet.const a₀)` is a Kan fibration. -/
theorem fibration_strictArrowOver_arrowShapeZero {X Y A B : SSet.{v}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] (i : A ⟶ B) (a₀ : A _⦋0⦌) :
    Fibration (strictArrowOver p (arrowShapeZero i) (SSet.const a₀)).hom := by
  let : Mono (arrowShapeZero i) := mono_arrowShapeZero i
  let : Mono (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A) :=
    SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  let : Fibration ((MonoidalClosed.pre (arrowShapeZero i)).app Y) := fibration_pre_of_mono _
  let : Fibration ((MonoidalClosed.pre (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)).app X) :=
    fibration_pre_of_mono (SSet.const a₀ : (Δ[0] : SSet.{v}) ⟶ A)
  let : Fibration (pullback.fst ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y)) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback
      (IsPullback.of_hasPullback ((ihom A).map p) ((MonoidalClosed.pre (arrowShapeZero i)).app Y)).flip
      (mem_fibrations _))
  let : Fibration (pointCotensorNatIso.hom.app X) :=
    (fibration_iff _).2 ((fibrations _).of_isIso _)
  dsimp only [strictArrowOver, Over.mk_hom, strictArrowEval]
  exact inferInstance

private theorem isLeftAnodyne_simplicialJoinInl_point' (K : SSet.{v}) :
    IsLeftAnodyne (simplicialJoinInl (Δ[0] : SSet.{v}) K) :=
  (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_simplicialJoinInl_point K)

private theorem isLeftAnodyne_δ_one_joinInl (K : SSet.{v}) :
    IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{v}) K) := by
  have hEq : stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{v}) K =
      simplicialJoinInl (Δ[0] : SSet.{v}) (simplicialJoin (Δ[0] : SSet.{v}) K) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{v}) Δ[0] K).inv ≫
        simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 K) := by
    have hA : simplicialJoinInl (Δ[0] : SSet.{v}) (simplicialJoin (Δ[0] : SSet.{v}) K) ≫
        (simplicialJoinAssociator (Δ[0] : SSet.{v}) Δ[0] K).inv =
        simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
          simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{v}) Δ[0]) K := by
      rw [Iso.comp_inv_eq, Category.assoc]
      have h1 := LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator
        (Δ[0] : SSet.{v}) Δ[0] K
      calc simplicialJoinInl (Δ[0] : SSet.{v}) (simplicialJoin (Δ[0] : SSet.{v}) K)
          = 𝟙 (Δ[0] : SSet.{v}) ≫
              simplicialJoinInl (Δ[0] : SSet.{v}) (simplicialJoin (Δ[0] : SSet.{v}) K) :=
              (Category.id_comp _).symm
        _ = simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{v}) ×ₘ simplicialJoinInl (Δ[0] : SSet.{v}) K) :=
              (simplicialJoinInl_naturality (𝟙 (Δ[0] : SSet.{v})) (simplicialJoinInl (Δ[0] : SSet.{v}) K)).symm
        _ = simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫
              (simplicialJoinInl (simplicialJoin (Δ[0] : SSet.{v}) Δ[0]) K ≫
                (simplicialJoinAssociator (Δ[0] : SSet.{v}) Δ[0] K).hom) :=
              congrArg (simplicialJoinInl (Δ[0] : SSet.{v}) Δ[0] ≫ ·) h1.symm
    rw [← Category.assoc, hA, Category.assoc, simplicialJoinInl_naturality, ← Category.assoc,
      simplicialJoinStdIso_inl]
    congr 1
    apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
  rw [hEq]
  apply (isLeftAnodyne_iff_leftAnodyneExtensions _).2
  apply leftFibrations.llp.comp_mem _ _
    (leftAnodyneExtensions_simplicialJoinInl_point (simplicialJoin (Δ[0] : SSet.{v}) K))
  apply leftFibrations.llp.comp_mem _ _ (fun _ _ _ _ ↦ inferInstance)
  have : IsIso (simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).hom ×ₘ 𝟙 K)) := by
    refine ⟨simplicialJoinBifunctor.map ((simplicialJoinStdIso 0 0).inv ×ₘ 𝟙 K), ?_, ?_⟩
    · rw [← Functor.map_comp]; simp
    · rw [← Functor.map_comp]; simp
  exact fun _ _ _ _ ↦ inferInstance

/-- Helper: naturality of `sectionSpaceRestrictTo` with `sectionSpacePullbackIso.inv`. -/
theorem sectionSpaceRestrictTo_pullbackIso_inv {E B S K' K : SSet.{v}}
    (p : E ⟶ B) (e : S ⟶ B) {π : K ⟶ S} {π' : K' ⟶ S} (w : K' ⟶ K) (hw : w ≫ π = π') :
    sectionSpaceRestrictTo p w (by rw [← Category.assoc, hw]) ≫
      (sectionSpacePullbackIso p e π').inv =
    (sectionSpacePullbackIso p e π).inv ≫
      sectionSpaceRestrictTo (pullback.snd p e) w hw := by
  subst hw
  have h1 := sectionSpacePullbackIso_restriction p e π w
  have h2 := congrArg (fun f ↦ (sectionSpacePullbackIso p e π).inv ≫ f ≫
    (sectionSpacePullbackIso p e (w ≫ π)).inv) h1
  simp only [Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id, Category.assoc] at h2
  rw [← sectionSpaceRestrictTo_rfl (pullback.snd p e) π w] at h2
  exact h2.symm

/-- Helper: congruence of `sectionSpaceRestrictTo` along equal restriction maps. -/
private theorem sectionSpaceRestrictTo_congr {E B A A' : SSet.{v}} (p : E ⟶ B)
    {g : A' ⟶ B} {g' : A ⟶ B} {k₁ k₂ : A ⟶ A'} (hk : k₁ = k₂)
    (h₁ : k₁ ≫ g = g') (h₂ : k₂ ≫ g = g') :
    sectionSpaceRestrictTo p k₁ h₁ = sectionSpaceRestrictTo p k₂ h₂ := by
  subst hk; rfl

/-- Helper: naturality of `sectionSpacePostcompose` with `sectionSpaceRestrictTo`. -/
theorem sectionSpacePostcompose_restrictTo {E E' S K' K : SSet.{v}}
    (p : E ⟶ S) (q : E' ⟶ S) (f : E ⟶ E') (hf : f ≫ q = p)
    {π : K ⟶ S} {π' : K' ⟶ S} (w : K' ⟶ K) (hw : w ≫ π = π') :
    sectionSpaceRestrictTo p w hw ≫ sectionSpacePostcompose p q f hf π' =
      sectionSpacePostcompose p q f hf π ≫ sectionSpaceRestrictTo q w hw := by
  subst hw
  exact sectionSpacePostcompose_restriction p q f hf w π

/-- A weak equivalence between Kan fibrations over the same base induces a weak equivalence
on every strict Kan fibre `kanFiber`. -/
theorem weakEquivalence_kanFiberMap {B : SSet.{v}} {U V : Over B}
    [Fibration U.hom] [Fibration V.hom] (f : U ⟶ V) [WeakEquivalence f.left]
    (b : (Δ[0] : SSet.{v}) ⟶ B) :
    WeakEquivalence (kanFiberMap f b) := by
  have hw : f.left ≫ V.hom = U.hom ≫ 𝟙 B := by rw [Category.comp_id, Over.w f]
  have h1 := weakEquivalence_fiberComparison_over_base f.left (𝟙 B) hw b
  let iso : kanFiber (Over.mk V.hom) (b ≫ 𝟙 B) ≅ kanFiber V b :=
    pullback.congrHom rfl (Category.comp_id b)
  have hEq : kanFiberMap f b =
      pullback.lift (pullback.fst U.hom b ≫ f.left) (pullback.snd U.hom b)
        (by
          dsimp only [Over.mk_hom]
          rw [Category.assoc, hw, ← Category.assoc, pullback.condition, Category.assoc]) ≫
      iso.hom := by
    apply pullback.hom_ext <;> simp [kanFiberMap, Over.pullback, iso]
  rw [hEq]
  let : IsIso iso.hom := iso.isIso_hom
  exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{v}).comp_mem _ _
    ((weakEquivalence_iff _).1 h1) ((weakEquivalences SSet.{v}).of_isIso iso.hom))

private theorem kanFiberMap_fst {B : SSet.{v}} {U V : Over B} (f : U ⟶ V)
    (b : (Δ[0] : SSet.{v}) ⟶ B) :
    kanFiberMap f b ≫ pullback.fst V.hom b = pullback.fst U.hom b ≫ f.left :=
  pullback.lift_fst _ _ _

private theorem kanFiberMap_snd {B : SSet.{v}} {U V : Over B} (f : U ⟶ V)
    (b : (Δ[0] : SSet.{v}) ⟶ B) :
    kanFiberMap f b ≫ pullback.snd V.hom b = pullback.snd U.hom b :=
  pullback.lift_snd _ _ _

/-- Any morphism `q : E ⟶ B` with RLP against `∂Δ[0] ⟶ Δ[0]` and `∂Δ[1] ⟶ Δ[1]` has
nonempty, path-connected strict fibres. -/
theorem connected_fibers_of_hasLiftingProperty_boundary_zero_one {E B : SSet.{v}}
    (q : E ⟶ B) [HasLiftingProperty (boundary.{v} 0).ι q] [HasLiftingProperty (boundary.{v} 1).ι q]
    (y : (Δ[0] : SSet.{v}) ⟶ B) :
    Nonempty ((kanFiber (Over.mk q) y) _⦋0⦌) ∧ Subsingleton (π₀ (kanFiber (Over.mk q) y)) := by
  have hPb := IsPullback.of_hasPullback q y
  let : HasLiftingProperty (boundary.{v} 0).ι (pullback.snd q y) :=
    hPb.hasLiftingProperty (boundary.{v} 0).ι
  let : HasLiftingProperty (boundary.{v} 1).ι (pullback.snd q y) :=
    hPb.hasLiftingProperty (boundary.{v} 1).ι
  have hB0Empty : ∀ {k : SimplexCategoryᵒᵖ} (x : (boundary.{v} 0 : SSet.{v}).obj k), False := by
    intro k x
    obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
    exact hr ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero r).symm⟩
  constructor
  · let f0 : (boundary.{v} 0 : SSet.{v}) ⟶ kanFiber (Over.mk q) y :=
      NatTrans.mk (fun _ ↦ TypeCat.ofHom fun x ↦ False.elim (hB0Empty x))
        (fun _ _ _ ↦ by ext x; exact False.elim (hB0Empty x))
    have sq0 : CommSq f0 (boundary.{v} 0).ι (pullback.snd q y) (𝟙 (Δ[0] : SSet.{v})) :=
      ⟨by apply NatTrans.ext; funext _; apply ConcreteCategory.hom_ext; intro x; exact False.elim (hB0Empty x)⟩
    exact ⟨SSet.yonedaEquiv sq0.lift⟩
  · constructor; intro a b'
    obtain ⟨a, rfl⟩ := π₀.mk_surjective a
    obtain ⟨b', rfl⟩ := π₀.mk_surjective b'
    have hConst : ∀ {k : SimplexCategoryᵒᵖ} (x : (boundary.{v} 1 : SSet.{v}).obj k)
        (i : Fin (k.unop.len + 1)),
        (stdSimplex.objEquiv x.1).toOrderHom i = (stdSimplex.objEquiv x.1).toOrderHom 0 := by
      intro k x i
      obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
      have hne1 : ((stdSimplex.objEquiv x.1).toOrderHom i).val ≠ r.val := fun h ↦ hr ⟨i, Fin.ext h⟩
      have hne0 : ((stdSimplex.objEquiv x.1).toOrderHom 0).val ≠ r.val := fun h ↦ hr ⟨0, Fin.ext h⟩
      apply Fin.ext
      have hi : ((stdSimplex.objEquiv x.1).toOrderHom i).val < 2 := ((stdSimplex.objEquiv x.1).toOrderHom i).isLt
      have h0 : ((stdSimplex.objEquiv x.1).toOrderHom 0).val < 2 := ((stdSimplex.objEquiv x.1).toOrderHom 0).isLt
      fin_cases r <;> omega
    let f : (∂Δ[1] : SSet.{v}) ⟶ kanFiber (Over.mk q) y :=
      { app := fun k ↦ TypeCat.ofHom fun x ↦
          if (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then
            (SSet.const a).app k ((stdSimplex.isTerminalObj₀.from Δ[1]).app k x.1)
          else
            (SSet.const b').app k ((stdSimplex.isTerminalObj₀.from Δ[1]).app k x.1)
        naturality := fun k₁ k₂ φ ↦ by
          apply ConcreteCategory.hom_ext; intro x
          have hEq : (stdSimplex.objEquiv (((boundary.{v} 1 : SSet.{v}).map φ x).1)).toOrderHom 0 =
              (stdSimplex.objEquiv x.1).toOrderHom 0 := hConst x (φ.unop.toOrderHom 0)
          change (if (stdSimplex.objEquiv (((boundary.{v} 1 : SSet.{v}).map φ x).1)).toOrderHom 0 = 0 then _ else _) =
            (kanFiber (Over.mk q) y).map φ (if (stdSimplex.objEquiv x.1).toOrderHom 0 = 0 then _ else _)
          rw [hEq]
          split_ifs
          · exact ConcreteCategory.congr_hom ((stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const a).naturality φ) x.1
          · exact ConcreteCategory.congr_hom ((stdSimplex.isTerminalObj₀.from Δ[1] ≫ SSet.const b').naturality φ) x.1 }
    have sq1 : CommSq f (boundary.{v} 1).ι (pullback.snd q y)
        (stdSimplex.isTerminalObj₀.from Δ[1]) :=
      ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    let e := sq1.lift
    have hSrc : (kanFiber (Over.mk q) y).δ 1 (SSet.yonedaEquiv e) = a := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      let v0 : (boundary.{v} 1 : SSet.{v}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm (0 : Fin 2), (SSet.mem_boundary_iff_notMem_range _).2
          ⟨1, fun ⟨i, hi⟩ ↦ by fin_cases i; exact absurd hi (by decide)⟩⟩
      have hv0 : SSet.const v0 ≫ (boundary.{v} 1).ι = stdSimplex.δ (1 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← hv0, Category.assoc, sq1.fac_left, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      change (if (0 : Fin 2) = 0 then
          (SSet.const a : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        else
          (SSet.const b' : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = a
      simp
    have hTgt : (kanFiber (Over.mk q) y).δ 0 (SSet.yonedaEquiv e) = b' := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      let v1 : (boundary.{v} 1 : SSet.{v}) _⦋0⦌ :=
        ⟨stdSimplex.obj₀Equiv.symm (1 : Fin 2), (SSet.mem_boundary_iff_notMem_range _).2
          ⟨0, fun ⟨i, hi⟩ ↦ by fin_cases i; exact absurd hi (by decide)⟩⟩
      have hv1 : SSet.const v1 ≫ (boundary.{v} 1).ι = stdSimplex.δ (0 : Fin 2) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← hv1, Category.assoc, sq1.fac_left, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      change (if (1 : Fin 2) = 0 then
          (SSet.const a : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
        else
          (SSet.const b' : (Δ[0] : SSet.{v}) ⟶ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = b'
      simp
    exact π₀.sound (Edge.mk (SSet.yonedaEquiv e) hSrc hTgt)

end Helpers

/-! ### Section 2: `coneFiberπ₀Equiv` and naturality / basepoint compatibility -/

section ConeFiberEquiv

variable {X Y : KanCat.{u}} (p : X ⟶ Y) [Fibration p.hom]

theorem fibration_liftedSpacesHom : Fibration (liftedSpacesHom p) := by
  dsimp only [liftedSpacesHom]
  have hEq : (spacesHom (spacesEdgeOfHom p)).hom = p.hom :=
    congrArg (fun f : X ⟶ Y ↦ f.hom) (spacesHom_spacesEdgeOfHom p)
  rw [hEq]
  exact fibration_uliftMap p.hom

/-- The section space of a cone `Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)`,
regarded as an object of `Over (spacesBaseSections (spaces.ofKan X))` via restriction at `v₀ ≫ inr`. -/
abbrev coneSectionOver {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    Over (spacesBaseSections (spaces.ofKan X)) :=
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  Over.mk (sectionSpaceRestrictTo spacesProj.{u} (g := Q.cone)
    (SSet.const v₀ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i))
    (by
      rw [Category.assoc, Q.base_eq, const_edgeDiagram_eq (spacesEdgeOfHom p) v₀
        (arrowShapeProj_zero_app i a₀)]))

instance fibration_coneSectionOver {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    Fibration (coneSectionOver p i a₀ Q).hom := by
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  have : Mono (SSet.const v₀ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) :=
    SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _)
    (SSet.const v₀ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i))
    (by
      rw [Category.assoc, Q.base_eq, const_edgeDiagram_eq (spacesEdgeOfHom p) v₀
        (arrowShapeProj_zero_app i a₀)])

omit [Fibration p.hom] in
theorem cone_eval_edge_eq {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
    let W := Q.eval v₀ (arrowShapeProj_zero_app i a₀)
    ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀)) ≫ Q.cone =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X) W).edge := by
  intro v₀ W
  have h1 : (simplicialOvercategoryVertexEquiv (SSet.const (spaces.ofKan X)) W).val =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀) ≫ Q.cone := by
    dsimp only [W, EdgeLimitCone.eval, edgeConeEval]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  have h2 := simplicialOvercategoryVertexEquiv_overcategoryVertex
    (overVertexEdgeStruct (spaces.ofKan X) W)
  rw [overcategoryVertex_overVertexEdgeStruct] at h2
  rw [Category.assoc, ← h1, h2, Iso.inv_hom_id_assoc]

/-- Restriction of `coneSectionOver p i a₀ Q` to `pointSliceFiberOver (Q.eval v₀ _)`. -/
def coneToVertexOver {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    coneSectionOver p i a₀ Q ⟶
      pointSliceFiberOver (Q.eval ((arrowShapeZero i).app (op ⦋0⦌) a₀)
        (arrowShapeProj_zero_app i a₀)) :=
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
    ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀))
    (cone_eval_edge_eq p i a₀ Q)) (by
      dsimp only [coneSectionOver, pointSliceFiberOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]
      congr 1
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, simplicialJoinInr_naturality])

omit [Fibration p.hom] in
theorem weakEquivalence_coneToVertexOver {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    WeakEquivalence (coneToVertexOver p i a₀ Q).left := by
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  let W := Q.eval v₀ (arrowShapeProj_zero_app i a₀)
  let w₁ : spaces.{u} _⦋0⦌ :=
    (simplicialOvercategoryProjection (SSet.const (spaces.ofKan X))).app (op ⦋0⦌) W
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀) =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i) := by
    have hL : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hL, simplicialJoinInl_naturality, Category.id_comp]
  have hq1 : stdSimplex.δ (1 : Fin 2) ≫
      SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X) W).edge = SSet.const w₁ := by
    rw [(overVertexEdgeStruct (spaces.ofKan X) W).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hq2 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i) ≫ Q.cone = SSet.const w₁ := by
    rw [← h1, Category.assoc, Category.assoc, ← Category.assoc (simplicialJoinStdIso 0 0).inv,
      cone_eval_edge_eq p i a₀ Q, hq1]
  have hW1 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) hq1) := by
    have hLA : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
      rw [stdSimplex.δ_one_eq_const]
      exact (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex_stdSimplex 1)
    exact weakEquivalence_sectionSpaceRestrictTo_leftAnodyne hLA spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hq1
  have hW2 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i)) hq2) :=
    weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_simplicialJoinInl_point' (arrowShape i)) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hq2
  have hFac : (coneToVertexOver p i a₀ Q).left ≫
      sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) hq1 =
      sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i)) hq2 := by
    change sectionSpaceRestrictTo spacesProj.{u}
        ((simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀))
        (cone_eval_edge_eq p i a₀ Q) ≫
      sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) hq1 = _
    rw [sectionSpaceRestrictTo_comp_eq]
    have key : ∀ {k₁ k₂ : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin (Δ[0] : SSet.{u + 1}) (arrowShape i)}
        (hk : k₁ = k₂) (h₁ : k₁ ≫ Q.cone = SSet.const w₁) (h₂ : k₂ ≫ Q.cone = SSet.const w₁),
        sectionSpaceRestrictTo spacesProj.{u} k₁ h₁ = sectionSpaceRestrictTo spacesProj.{u} k₂ h₂ := by
      rintro _ _ rfl _ _; rfl
    exact key (by simpa only [Category.assoc] using h1) _ _
  exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
    ((weakEquivalence_iff _).1 hW1) (hFac ▸ (weakEquivalence_iff _).1 hW2))

/-- The canonical comparison map from `sectionSpace spacesProj Q.cone` to
`strictArrowShapeModel (liftedSpacesHom p) (arrowShapeZero i)`. -/
def coneToZeroModelMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    sectionSpace spacesProj.{u} Q.cone ⟶
      strictArrowShapeModel (liftedSpacesHom p) (arrowShapeZero i) :=
  let e := spacesEdgeOfHom p
  let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let p' := liftedSpacesHom p
  sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) Q.base_eq ≫
    (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) (arrowShapeProj i)).inv ≫
    sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w (arrowShapeProj i) ≫
    (sectionSpaceArrowFiberIso p' (isPullback_arrowShapeZero i)).hom

omit [Fibration p.hom] in
theorem weakEquivalence_coneToZeroModelMap (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    WeakEquivalence (coneToZeroModelMap p E i Q) := by
  let e := spacesEdgeOfHom p
  let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let p' := liftedSpacesHom p
  have h1 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) Q.base_eq) :=
    weakEquivalence_sectionSpaceRestrictTo_base_of_isLimit Q.cone Q.isLimit Q.base_eq
  have h2 : WeakEquivalence (sectionSpacePullbackIso spacesProj.{u}
      (SSet.yonedaEquiv.symm e.edge) (arrowShapeProj i)).inv :=
    (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
  have h3 : WeakEquivalence (sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w
      (arrowShapeProj i)) :=
    weakEquivalence_of_hasSimplicialHomotopyInverse _
      (E.isSecEquiv (Over.mk (arrowShapeProj i))).2.2
  have h4 : WeakEquivalence (sectionSpaceArrowFiberIso p' (isPullback_arrowShapeZero i)).hom :=
    (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
  dsimp only [coneToZeroModelMap]
  exact inferInstance

omit [Fibration p.hom] in
/-- General base-compatibility lemma for restricting a cone `q : Δ[0] ★ S ⟶ spaces.{u}` over
`π ≫ e.edge` to its strict arrow model over `baseSectionsToLiftedXMap p E`. -/
private theorem sectionSpaceConeToZero_over (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {S₀ S : SSet.{u + 1}} {ι₀ : S₀ ⟶ S} {π : S ⟶ (Δ[1] : SSet.{u + 1})}
    (hPB : IsPullback ι₀ (stdSimplex.isTerminalObj₀.from S₀) π (stdSimplex.δ (1 : Fin 2)))
    (a₀ : (Δ[0] : SSet.{u + 1}) ⟶ S₀)
    {q : simplicialJoin (Δ[0] : SSet.{u + 1}) S ⟶ spaces.{u}}
    (hq : simplicialJoinInr (Δ[0] : SSet.{u + 1}) S ≫ q =
      π ≫ SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge)
    {k₀ : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin (Δ[0] : SSet.{u + 1}) S}
    (hk₀_eq : k₀ = (a₀ ≫ ι₀) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) S)
    (hk₀ : k₀ ≫ q = SSet.const (spaces.ofKan X)) :
    let e := spacesEdgeOfHom p
    let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
    let p' := liftedSpacesHom p
    (sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr (Δ[0] : SSet.{u + 1}) S) hq ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) π).inv ≫
      sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w π ≫
      (sectionSpaceArrowFiberIso p' hPB).hom) ≫
      strictArrowEval p' ι₀ a₀ =
    sectionSpaceRestrictTo spacesProj.{u} k₀ hk₀ ≫ baseSectionsToLiftedXMap p E := by
  intro e π_e p'
  have hSrc : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge =
      SSet.const (spaces.ofKan X) := by
    rw [e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hProj : (a₀ ≫ ι₀) ≫ π = stdSimplex.δ (1 : Fin 2) := by
    rw [Category.assoc, hPB.w, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (a₀ ≫ stdSimplex.isTerminalObj₀.from S₀) (𝟙 _),
      Category.id_comp]
  have hEval := sectionSpaceArrowFiberIso_eval p' hPB a₀
  have hPost := sectionSpacePostcompose_restrictTo π_e (arrowFiberProj p') E.hom.left E.hom.w
    (a₀ ≫ ι₀) hProj
  have hPb := sectionSpaceRestrictTo_pullbackIso_inv spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
    (a₀ ≫ ι₀) hProj
  have hBase' := (baseSectionsToLiftedXMap_eq_postcompose p E).symm
  dsimp only [strictArrowEval, e, π_e, p'] at hEval hPost hPb hBase' ⊢
  rw [Category.assoc, Category.assoc, Category.assoc, hEval,
    ← Category.assoc (sectionSpacePostcompose _ _ _ _ _), ← hPost,
    Category.assoc, ← Category.assoc (sectionSpacePullbackIso _ _ _).inv, ← hPb,
    Category.assoc, hBase',
    ← Category.assoc (sectionSpacePullbackIso _ _ _).inv, Iso.inv_hom_id, Category.id_comp,
    ← Category.assoc (sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr _ _) _),
    sectionSpaceRestrictTo_comp_eq, ← Category.assoc]
  have hCast : ∀ {g₁ g₂ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (hg : g₁ = g₂)
      {k : (Δ[0] : SSet.{u + 1}) ⟶ simplicialJoin (Δ[0] : SSet.{u + 1}) S}
      (hk : k ≫ q = g₁),
      sectionSpaceRestrictTo spacesProj.{u} k hk ≫
        (eqToIso (congrArg (sectionSpace spacesProj.{u}) hg)).hom =
      sectionSpaceRestrictTo spacesProj.{u} k (hk.trans hg) := by
    rintro g₁ _ rfl k hk; simp
  rw [hCast hSrc]
  exact congrArg (· ≫ baseSectionsToLiftedXMap p E)
    (sectionSpaceRestrictTo_congr spacesProj.{u} hk₀_eq.symm _ hk₀)

omit [Fibration p.hom] in
/-- `coneToZeroModelMap p E i Q` lies over `baseSectionsToLiftedXMap p E`. -/
theorem coneToZeroModelMap_over (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)) :
    coneToZeroModelMap p E i Q ≫
      strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) =
    (coneSectionOver p i a₀ Q).hom ≫ baseSectionsToLiftedXMap p E :=
  sectionSpaceConeToZero_over p E (isPullback_arrowShapeZero i) (SSet.const a₀) Q.base_eq
    (by rw [← SSet.const_comp])
    (by
      rw [Category.assoc, Q.base_eq, edgeDiagram, ← SSet.const_comp,
        Category.assoc, ← Category.assoc (arrowShapeZero i), arrowShapeZero_proj,
        ← Category.assoc, SSet.comp_const, const_zero_comp_edge])

/-- Fiber map from `kanFiber (coneSectionOver p i a₀ Q) b` to
`kanFiber (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)) (b ≫ baseSectionsToLiftedXMap p E)`. -/
def coneToZeroModelFiber (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    kanFiber (coneSectionOver p i a₀ Q) b ⟶
      kanFiber (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀))
        (b ≫ baseSectionsToLiftedXMap p E) :=
  pullback.lift
    (pullback.fst (coneSectionOver p i a₀ Q).hom b ≫ coneToZeroModelMap p E i Q)
    (pullback.snd (coneSectionOver p i a₀ Q).hom b)
    (by
      change (pullback.fst (coneSectionOver p i a₀ Q).hom b ≫ coneToZeroModelMap p E i Q) ≫
          strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) = _
      rw [Category.assoc, coneToZeroModelMap_over p E i a₀ Q, ← Category.assoc,
        pullback.condition, Category.assoc])

theorem weakEquivalence_coneToZeroModelFiber (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    WeakEquivalence (coneToZeroModelFiber p E i a₀ Q b) := by
  let : X.obj.KanComplex := X.property
  let : Y.obj.KanComplex := Y.property
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan X)).obj).KanComplex := by
    have : (spaces.vertexEquiv (spaces.ofKan X)).obj.KanComplex := (spaces.vertexEquiv _).property
    infer_instance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan Y)).obj).KanComplex := by
    have : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex := (spaces.vertexEquiv _).property
    infer_instance
  let : Fibration (liftedSpacesHom p) := fibration_liftedSpacesHom p
  let : Fibration (strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)) :=
    fibration_strictArrowOver_arrowShapeZero (liftedSpacesHom p) i a₀
  let : WeakEquivalence (coneToZeroModelMap p E i Q) :=
    weakEquivalence_coneToZeroModelMap p E i Q
  let : WeakEquivalence (baseSectionsToLiftedXMap p E) :=
    weakEquivalence_baseSectionsToLiftedXMap p E
  exact weakEquivalence_fiberComparison_over_base
    (r := (coneSectionOver p i a₀ Q).hom)
    (q := strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀))
    (coneToZeroModelMap p E i Q) (baseSectionsToLiftedXMap p E)
    (coneToZeroModelMap_over p E i a₀ Q) b

/-- The retraction comparison in `Over (lifted X)`:
`strictArrowOver p' i (SSet.const a₀) ⟶ strictArrowOver p' (arrowShapeZero i) (SSet.const a₀)`. -/
def retractComparisonOver {X' Y' A B : SSet.{v}} (p' : X' ⟶ Y') (i : A ⟶ B) (a₀ : A _⦋0⦌) :
    strictArrowOver p' i (SSet.const a₀) ⟶ strictArrowOver p' (arrowShapeZero i) (SSet.const a₀) :=
  Over.homMk (strictArrowShapeRetractComparison p' i) (by
    dsimp only [strictArrowOver, Over.mk_hom, strictArrowEval]
    rw [strictArrowShapeRetractComparison_fst_assoc])

theorem weakEquivalence_kanFiberMap_retractComparisonOver
    {X' Y' A B : SSet.{v}} [X'.KanComplex] [Y'.KanComplex] (p' : X' ⟶ Y') [Fibration p']
    (i : A ⟶ B) (a₀ : A _⦋0⦌)
    [Fibration (strictArrowOver p' i (SSet.const a₀)).hom]
    (x₀ : (Δ[0] : SSet.{v}) ⟶ X') :
    WeakEquivalence (kanFiberMap (retractComparisonOver p' i a₀) x₀) := by
  let : Fibration (strictArrowOver p' (arrowShapeZero i) (SSet.const a₀)).hom :=
    fibration_strictArrowOver_arrowShapeZero p' i a₀
  let : WeakEquivalence (retractComparisonOver p' i a₀).left :=
    weakEquivalence_strictArrowShapeRetractComparison p' i
  exact weakEquivalence_kanFiberMap (retractComparisonOver p' i a₀) x₀

/-- **Main cone-to-strict-Kan fibrewise `π₀` equivalence**: for any Kan fibration `p : X ⟶ Y`,
`E : ArrowFiberEquivalence (spacesEdgeOfHom p)`, and any `Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i)`,
a canonical bijection between `π₀` of the homotopy fibre of `Q.eval v₀` over `b` and `π₀` of the
strict Kan fibre `kanFiber (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)) (b ≫ baseSectionsToLiftedXMap p E)`. -/
def coneFiberπ₀Equiv (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    [Fibration (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)).hom]
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    π₀ (pointSliceFiber (Q.eval ((arrowShapeZero i).app (op ⦋0⦌) a₀)
        (arrowShapeProj_zero_app i a₀)) b) ≃
      π₀ (kanFiber (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀))
        (b ≫ baseSectionsToLiftedXMap p E)) := by
  let : (spaces.vertexEquiv (spaces.ofKan X)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : Fibration (liftedSpacesHom p) := fibration_liftedSpacesHom p
  let : WeakEquivalence (coneToVertexOver p i a₀ Q).left := weakEquivalence_coneToVertexOver p i a₀ Q
  let : WeakEquivalence (kanFiberMap (coneToVertexOver p i a₀ Q) b) :=
    weakEquivalence_kanFiberMap (coneToVertexOver p i a₀ Q) b
  let : WeakEquivalence (coneToZeroModelFiber p E i a₀ Q b) :=
    weakEquivalence_coneToZeroModelFiber p E i a₀ Q b
  let : WeakEquivalence (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
      (b ≫ baseSectionsToLiftedXMap p E)) :=
    weakEquivalence_kanFiberMap_retractComparisonOver (liftedSpacesHom p) i a₀ _
  exact (Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
      (kanFiberMap (coneToVertexOver p i a₀ Q) b))).symm.trans <|
    (Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
      (coneToZeroModelFiber p E i a₀ Q b))).trans
    (Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
      (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
        (b ≫ baseSectionsToLiftedXMap p E)))).symm

/-- Characterizing equation of `coneFiberπ₀Equiv`: pushing `u ∈ π₀(kanFiber (coneSectionOver p i a₀ Q) b)`
along `coneToVertexOver` and then `coneFiberπ₀Equiv` followed by `retractComparisonOver` agrees with
pushing `u` along `coneToZeroModelFiber`. -/
theorem coneFiberπ₀Equiv_spec (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    [Fibration (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)).hom]
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (u : π₀ (kanFiber (coneSectionOver p i a₀ Q) b)) :
    mapπ₀ (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
        (b ≫ baseSectionsToLiftedXMap p E))
      (coneFiberπ₀Equiv p E i a₀ Q b (mapπ₀ (kanFiberMap (coneToVertexOver p i a₀ Q) b) u)) =
    mapπ₀ (coneToZeroModelFiber p E i a₀ Q b) u := by
  let : (spaces.vertexEquiv (spaces.ofKan X)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : Fibration (liftedSpacesHom p) := fibration_liftedSpacesHom p
  let : WeakEquivalence (coneToVertexOver p i a₀ Q).left := weakEquivalence_coneToVertexOver p i a₀ Q
  let : WeakEquivalence (kanFiberMap (coneToVertexOver p i a₀ Q) b) :=
    weakEquivalence_kanFiberMap (coneToVertexOver p i a₀ Q) b
  let : WeakEquivalence (coneToZeroModelFiber p E i a₀ Q b) :=
    weakEquivalence_coneToZeroModelFiber p E i a₀ Q b
  let : WeakEquivalence (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
      (b ≫ baseSectionsToLiftedXMap p E)) :=
    weakEquivalence_kanFiberMap_retractComparisonOver (liftedSpacesHom p) i a₀ _
  dsimp only [coneFiberπ₀Equiv, Equiv.trans_apply]
  let e1 := Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (coneToVertexOver p i a₀ Q) b))
  let e2 := Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
    (coneToZeroModelFiber p E i a₀ Q b))
  let e3 := Equiv.ofBijective _ (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
      (b ≫ baseSectionsToLiftedXMap p E)))
  change e3 (e3.symm (e2 (e1.symm (e1 u)))) = e2 u
  rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
/-- **Naturality of `coneFiberπ₀Equiv`** along any restriction `EdgeLimitCone.res` induced by
`arrowShapeMap u v w`. -/
theorem coneFiberπ₀Equiv_res (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A' B' A B : SSet.{u + 1}} {i' : A' ⟶ B'} {i : A ⟶ B}
    (u : A' ⟶ A) (v : B' ⟶ B) (w : u ≫ i = i' ≫ v)
    (a₀ : A _⦋0⦌) (a₀' : A' _⦋0⦌) (ha₀ : u.app (op ⦋0⦌) a₀' = a₀)
    [Fibration (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)).hom]
    [Fibration (strictArrowOver (liftedSpacesHom p) i' (SSet.const a₀')).hom]
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (Q' : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i'))
    (m : Edge (Q.eval ((arrowShapeZero i).app (op ⦋0⦌) a₀) (arrowShapeProj_zero_app i a₀))
              (Q'.eval ((arrowShapeZero i').app (op ⦋0⦌) a₀') (arrowShapeProj_zero_app i' a₀')))
    (hm : letI : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
            (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
            quasicategory_simplicialOvercategory _
          homMk m = Q.res Q' (arrowShapeMap u v w) (arrowShapeMap_proj u v w)
            ((arrowShapeZero i).app (op ⦋0⦌) a₀) (arrowShapeProj_zero_app i a₀)
            ((arrowShapeZero i').app (op ⦋0⦌) a₀') (arrowShapeProj_zero_app i' a₀')
            (by
              change (arrowShapeZero i' ≫ arrowShapeMap u v w).app (op ⦋0⦌) a₀' = _
              rw [arrowShapeZero_map, NatTrans.comp_app, types_comp_apply, ha₀]))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (c : π₀ (pointSliceFiber (Q.eval ((arrowShapeZero i).app (op ⦋0⦌) a₀)
        (arrowShapeProj_zero_app i a₀)) b)) :
    coneFiberπ₀Equiv p E i' a₀' Q' b (fiberπ₀Map m b c) =
      mapπ₀ (kanFiberMap (strictArrowOverMap (liftedSpacesHom p) u v w (by
          rw [SSet.const_comp, ha₀]))
        (b ≫ baseSectionsToLiftedXMap p E)) (coneFiberπ₀Equiv p E i a₀ Q b c) := by
  let e := spacesEdgeOfHom p
  let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let p' := liftedSpacesHom p
  let φ : arrowShape i' ⟶ arrowShape i := arrowShapeMap u v w
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  let v₀' := (arrowShapeZero i').app (op ⦋0⦌) a₀'
  have hφv : φ.app (op ⦋0⦌) v₀' = v₀ := by
    change (arrowShapeZero i' ≫ arrowShapeMap u v w).app (op ⦋0⦌) a₀' = _
    rw [arrowShapeZero_map, NatTrans.comp_app, types_comp_apply, ha₀]
  let : (spaces.vertexEquiv (spaces.ofKan X)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : Fibration p' := fibration_liftedSpacesHom p
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram e (arrowShapeProj i'))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  -- Extract a representing edge `e_cone` in `spaces_{/edgeDiagram e (arrowShapeProj i')}` for `Q.res Q' φ`.
  let R_φ := simplicialOvercategoryRestrict φ (edgeDiagram_precomp e φ (arrowShapeMap_proj u v w))
  let srcCone := R_φ.app (op ⦋0⦌) (coneSliceVertex Q.cone Q.base_eq)
  let tgtCone := coneSliceVertex Q'.cone Q'.base_eq
  let uHom := (isTerminal_coneSliceVertex Q'.base_eq Q'.isLimit).some.from (HomotopyCategory.mk srcCone)
  obtain ⟨e_coneRaw, he_coneRaw⟩ := exists_edge_of_homotopyCategory_hom uHom
  let e_cone : Edge srcCone tgtCone := e_coneRaw
  let R_v' := simplicialOvercategoryRestrict (SSet.const v₀' : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i')
    (const_edgeDiagram_eq e v₀' (arrowShapeProj_zero_app i' a₀'))
  have hSrcEval : R_v'.app (op ⦋0⦌) srcCone = Q.eval v₀ (arrowShapeProj_zero_app i a₀) :=
    edgeConeEval_restrict e φ (arrowShapeMap_proj u v w) Q.cone Q.base_eq v₀'
      (arrowShapeProj_zero_app i' a₀') v₀ (arrowShapeProj_zero_app i a₀) hφv
  let m_res : Edge (Q.eval v₀ (arrowShapeProj_zero_app i a₀))
      (Q'.eval v₀' (arrowShapeProj_zero_app i' a₀')) :=
    (e_cone.map R_v').ofEq hSrcEval rfl
  have hm_eq : homMk m = homMk m_res := by
    rw [hm]
    dsimp only [EdgeLimitCone.res, edgeConeResMap]
    change eqToHom (congrArg HomotopyCategory.mk hSrcEval.symm) ≫
        (mapHomotopyCategory R_v').map uHom = homMk m_res
    rw [← he_coneRaw]
    have key : ∀ {a b : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌} (hab : a = b)
        (g : Edge a (Q'.eval v₀' (arrowShapeProj_zero_app i' a₀'))),
        eqToHom (congrArg HomotopyCategory.mk hab.symm) ≫ homMk g = homMk (g.ofEq hab rfl) := by
      rintro a _ rfl g; rw [eqToHom_refl, Category.id_comp]; rfl
    exact key hSrcEval (e_cone.map R_v')
  rw [fiberπ₀Map_eq_of_homMk_eq hm_eq b]
  -- Now work with `H : Δ[1] ★ arrowShape i' ⟶ spaces.{u}` classified by `e_cone`.
  let H : simplicialJoin (Δ[1] : SSet.{u + 1}) (arrowShape i') ⟶ spaces.{u} :=
    (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i')) Δ[1]
      (SSet.yonedaEquiv.symm e_cone.edge)).val
  have hH_inr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i') ≫ H =
      edgeDiagram e (arrowShapeProj i') :=
    (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i')) Δ[1]
      (SSet.yonedaEquiv.symm e_cone.edge)).property
  have hH_src : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i')) ≫ H =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ) ≫ Q.cone := by
    have h1 : (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i')) Δ[0]
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_cone.edge)).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i')) ≫ H :=
      simplicialOvercategoryHomEquiv_naturality _ _ _
    have hD1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_cone.edge =
        SSet.yonedaEquiv.symm srcCone := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_cone.src_eq
    rw [← h1, hD1, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [srcCone]
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
      simplicialOvercategoryHomEquiv_restrict, ← simplicialOvercategoryVertexEquiv_apply_val,
      coneSliceVertex, Equiv.apply_symm_apply]
  have hH_tgt : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i')) ≫ H =
      Q'.cone := by
    have h0 : (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i')) Δ[0]
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_cone.edge)).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i')) ≫ H :=
      simplicialOvercategoryHomEquiv_naturality _ _ _
    have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_cone.edge =
        SSet.yonedaEquiv.symm tgtCone := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_cone.tgt_eq
    rw [← h0, hD0, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [tgtCone, coneSliceVertex]; rw [Equiv.apply_symm_apply]
  have hH_edge : ((simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v₀')) ≫ H =
      edgeSimplexInSpaces m_res := by
    dsimp only [edgeSimplexInSpaces]
    have hEd : (SSet.yonedaEquiv.symm m_res.edge : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        SSet.yonedaEquiv.symm e_cone.edge ≫ R_v' := (SSet.yonedaEquiv_symm_comp e_cone.edge R_v').symm
    rw [hEd, simplicialOvercategoryHomEquiv_restrict, Category.assoc]
  -- Define `MidOver` for `(𝟙 ★ φ) ≫ Q.cone` and `MOver` for `H`, both over `spacesBaseSections`.
  let qMid : simplicialJoin (Δ[0] : SSet.{u + 1}) (arrowShape i') ⟶ spaces.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ) ≫ Q.cone
  have hqMid_base : ((SSet.const v₀' : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i') ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) ≫ qMid =
      SSet.const (spaces.ofKan X) := by
    dsimp only [qMid]
    rw [Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
      Category.assoc, Q.base_eq, ← Category.assoc, SSet.const_comp, hφv,
      const_edgeDiagram_eq e v₀ (arrowShapeProj_zero_app i a₀)]
  have hH_base : ((SSet.const v₀' : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i') ≫
      simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i')) ≫ H =
      SSet.const (spaces.ofKan X) := by
    rw [Category.assoc, hH_inr, const_edgeDiagram_eq e v₀' (arrowShapeProj_zero_app i' a₀')]
  let MidOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (SSet.const v₀' ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hqMid_base)
  let MOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (SSet.const v₀' ≫ simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i')) hH_base)
  have hFibMid : Fibration MidOver.hom := by
    have : Mono (SSet.const v₀' ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hqMid_base
  have hFibM : Fibration MOver.hom := by
    have : Mono (SSet.const v₀' ≫ simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i')) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hH_base
  -- Morphisms in `Over (spacesBaseSections (spaces.ofKan X))`:
  let fromQ : coneSectionOver p i a₀ Q ⟶ MidOver :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ)) rfl) (by
      dsimp only [coneSectionOver, MidOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, ← Category.assoc, SSet.const_comp, hφv])
  let toMid : MOver ⟶ MidOver :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i'))) hH_src) (by
      dsimp only [MOver, MidOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
  let toQ' : MOver ⟶ coneSectionOver p i' a₀' Q' :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i'))) hH_tgt) (by
      dsimp only [MOver, coneSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
  let toEdge : MOver ⟶ edgeSectionOver m_res :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      ((simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v₀')) hH_edge) (by
      dsimp only [MOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          (simplicialJoinStdIso 1 0).inv = simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h2, simplicialJoinInr_naturality])
  let midToVertex : MidOver ⟶ pointSliceFiberOver (Q.eval v₀ (arrowShapeProj_zero_app i a₀)) :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀'))
      (by
        dsimp only [qMid]
        rw [Category.assoc, ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
          prod_comp, Category.id_comp, SSet.const_comp, hφv, ← Category.assoc]
        exact cone_eval_edge_eq p i a₀ Q)) (by
      dsimp only [MidOver, pointSliceFiberOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, simplicialJoinInr_naturality])
  -- Commutativity of the vertex/edge triangles in `Over (spacesBaseSections (spaces.ofKan X))`:
  have hFromQ_vert : fromQ ≫ midToVertex = coneToVertexOver p i a₀ Q := by
    apply Over.OverMorphism.ext
    simp only [fromQ, midToVertex, coneToVertexOver, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq]; congr 1
    rw [Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp, hφv]
  have hToEdge_src : toEdge ≫ edgeSectionSrcMap m_res = toMid ≫ midToVertex := by
    apply Over.OverMorphism.ext
    simp only [toEdge, edgeSectionSrcMap, toMid, midToVertex, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    apply sectionSpaceRestrictTo_congr spacesProj.{u}
    rw [← Category.assoc]
    erw [joinStdIso_face_left (1 : Fin 2)]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have hToEdge_tgt : toEdge ≫ edgeSectionTgtMap m_res = toQ' ≫ coneToVertexOver p i' a₀' Q' := by
    apply Over.OverMorphism.ext
    simp only [toEdge, edgeSectionTgtMap, toQ', coneToVertexOver, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    apply sectionSpaceRestrictTo_congr spacesProj.{u}
    rw [← Category.assoc]
    erw [joinStdIso_face_left (0 : Fin 2)]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  -- `toMid` is a `WeakEquivalence` (by 2-out-of-3 against `simplicialJoinInl Δ[0] (arrowShape i')`
  -- and `stdSimplex.δ 1 ≫ simplicialJoinInl Δ[1] (arrowShape i')`, both left anodyne).
  have hWeToMid : WeakEquivalence toMid.left := by
    have hCompInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i') ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i')) =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i') :=
      simplicialJoinInl_naturality _ _
    let apex := (simplicialOvercategoryProjection (SSet.const (spaces.ofKan X))).app (op ⦋0⦌)
      (Q.eval v₀ (arrowShapeProj_zero_app i a₀))
    have hqMid_inl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i') ≫ qMid = SSet.const apex := by
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀') =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i') := by
        have hL : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
        rw [← Category.assoc, hL, simplicialJoinInl_naturality, Category.id_comp]
      rw [← h1, Category.assoc, Category.assoc]
      dsimp only [qMid]
      rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
        prod_comp, Category.id_comp, SSet.const_comp, hφv, ← Category.assoc (simplicialJoinStdIso 0 0).inv,
        cone_eval_edge_eq p i a₀ Q,
        (overVertexEdgeStruct (spaces.ofKan X) _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    have hH_inl : (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i')) ≫ H =
        SSet.const apex := by
      rw [← hCompInl, Category.assoc, hH_src, hqMid_inl]
    have hW1 := weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_simplicialJoinInl_point' (arrowShape i')) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hqMid_inl
    have hW2 := weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_δ_one_joinInl (arrowShape i')) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hH_inl
    have hFac : toMid.left ≫ sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i')) hqMid_inl =
        sectionSpaceRestrictTo spacesProj.{u}
          (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i')) hH_inl := by
      change sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i'))) hH_src ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i')) hqMid_inl = _
      rw [sectionSpaceRestrictTo_comp_eq]
      exact sectionSpaceRestrictTo_congr spacesProj.{u} hCompInl _ _
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hW1) (hFac ▸ (weakEquivalence_iff _).1 hW2))
  -- Strict zero-model transition map induced by `(u, φ)`.
  let zeroMap : strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) ⟶
      strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀') :=
    strictArrowOverMap (liftedSpacesHom p) u φ (arrowShapeZero_map u v w).symm
      (by rw [SSet.const_comp, ha₀])
  -- Key strict compatibility: `fromQ` and `toMid` and `toQ'` commute with `coneToZeroModelMap`!
  have hStrictComp : toMid.left ≫ sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i'))
      (by
        dsimp only [qMid]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Q.base_eq,
          edgeDiagram_precomp e φ (arrowShapeMap_proj u v w)]) =
      toQ'.left ≫ sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) Q'.base_eq := by
    change sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i'))) hH_src ≫ _ =
      sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i'))) hH_tgt ≫ _
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    apply sectionSpaceRestrictTo_congr spacesProj.{u}
    rw [simplicialJoinInr_naturality, simplicialJoinInr_naturality]
  have hFromQ_strict : fromQ.left ≫ sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i'))
      (by
        dsimp only [qMid]
        rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Q.base_eq,
          edgeDiagram_precomp e φ (arrowShapeMap_proj u v w)]) ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) (arrowShapeProj i')).inv ≫
      sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w (arrowShapeProj i') ≫
      (sectionSpaceArrowFiberIso p' (isPullback_arrowShapeZero i')).hom =
      coneToZeroModelMap p E i Q ≫ zeroMap.left := by
    have hMidBase' : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i') ≫ qMid =
        edgeDiagram (spacesEdgeOfHom p) (arrowShapeProj i') := by
      dsimp only [qMid]
      rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Q.base_eq,
        edgeDiagram_precomp (spacesEdgeOfHom p) φ (arrowShapeMap_proj u v w)]
    have hFromQ_map : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ) ≫ Q.cone = qMid := rfl
    change sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ)) hFromQ_map ≫
      sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hMidBase' ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i')).inv ≫
      sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
        (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i') ≫
      (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i')).hom =
      (sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) Q.base_eq ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
      sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
        (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
      (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom) ≫
      strictArrowShapeMap (liftedSpacesHom p) u φ (arrowShapeZero_map u v w).symm
    have hRes : sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ φ)) hFromQ_map ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hMidBase' =
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) Q.base_eq ≫
        sectionSpaceRestrictTo spacesProj.{u} φ
          (edgeDiagram_precomp (spacesEdgeOfHom p) φ (arrowShapeMap_proj u v w)) := by
      rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
      exact sectionSpaceRestrictTo_congr spacesProj.{u}
        (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) φ) _ _
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hRes]
    simp only [Category.assoc]
    rw [← Category.assoc (sectionSpaceRestrictTo spacesProj.{u} φ _),
      sectionSpaceRestrictTo_pullbackIso_inv spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) φ
        (arrowShapeMap_proj u v w),
      Category.assoc, ← Category.assoc (sectionSpaceRestrictTo (pullback.snd spacesProj.{u} _) φ _),
      sectionSpacePostcompose_restrictTo (pullback.snd spacesProj.{u} _) (arrowFiberProj (liftedSpacesHom p))
        E.hom.left E.hom.w φ (arrowShapeMap_proj u v w),
      Category.assoc,
      sectionSpaceArrowFiberIso_naturality (liftedSpacesHom p) (isPullback_arrowShapeZero i)
        (isPullback_arrowShapeZero i') u φ (arrowShapeMap_proj u v w) (arrowShapeZero_map u v w).symm]
    rfl
  -- Now chase an element `x` lifting `c` through `MOver`!
  let : WeakEquivalence (coneToVertexOver p i a₀ Q).left := weakEquivalence_coneToVertexOver p i a₀ Q
  let : WeakEquivalence (kanFiberMap (coneToVertexOver p i a₀ Q) b) :=
    weakEquivalence_kanFiberMap (coneToVertexOver p i a₀ Q) b
  obtain ⟨x, hx⟩ := (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (coneToVertexOver p i a₀ Q) b)).2 c
  let : Fibration MOver.hom := hFibM
  let : Fibration MidOver.hom := hFibMid
  let : WeakEquivalence toMid.left := hWeToMid
  let : WeakEquivalence (kanFiberMap toMid b) :=
    weakEquivalence_kanFiberMap toMid b
  obtain ⟨z, hz⟩ := (bijective_mapπ₀_of_weakEquivalence (kanFiberMap toMid b)).2
    (mapπ₀ (kanFiberMap fromQ b) x)
  -- Helper: functoriality of `kanFiberMap` on `π₀`.
  have hFibComp {U V W' : Over (spacesBaseSections (spaces.ofKan X))}
      (f₁ : U ⟶ V) (f₂ : V ⟶ W') (t : π₀ (kanFiber U b)) :
      mapπ₀ (kanFiberMap f₂ b) (mapπ₀ (kanFiberMap f₁ b) t) = mapπ₀ (kanFiberMap (f₁ ≫ f₂) b) t := by
    rw [← SSet.mapπ₀_comp_apply]; congr 1
    change ((Over.pullback b).map f₁ ≫ (Over.pullback b).map f₂).left = _
    rw [← CategoryTheory.Functor.map_comp]
  -- Step A: `fiberπ₀Map m_res b c = mapπ₀ (kanFiberMap (coneToVertexOver p i' a₀' Q') b) (mapπ₀ (kanFiberMap toQ' b) z)`!
  have hSrcZ : mapπ₀ (kanFiberMap (edgeSectionSrcMap m_res) b) (mapπ₀ (kanFiberMap toEdge b) z) = c := by
    rw [hFibComp, hToEdge_src, ← hFibComp, hz, hFibComp, hFromQ_vert, hx]
  have hFiberM : fiberπ₀Map m_res b c =
      mapπ₀ (kanFiberMap (coneToVertexOver p i' a₀' Q') b) (mapπ₀ (kanFiberMap toQ' b) z) := by
    rw [← hSrcZ, fiberπ₀Map_apply, hFibComp, hToEdge_tgt, ← hFibComp]
  -- Step B: Since `retractComparisonOver p' i' a₀'` is bijective on `π₀` of fibers, it suffices to
  -- check equality after applying `mapπ₀ (kanFiberMap (retractComparisonOver p' i' a₀') _)`.
  let : WeakEquivalence (kanFiberMap (retractComparisonOver p' i' a₀')
      (b ≫ baseSectionsToLiftedXMap p E)) :=
    weakEquivalence_kanFiberMap_retractComparisonOver p' i' a₀' _
  apply (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (retractComparisonOver p' i' a₀') (b ≫ baseSectionsToLiftedXMap p E))).1
  rw [hFiberM, coneFiberπ₀Equiv_spec p E i' a₀' Q' b (mapπ₀ (kanFiberMap toQ' b) z)]
  -- Compare RHS: `retractComparisonOver ∘ strictArrowOverMap = zeroMap ∘ retractComparisonOver`!
  have hRetNat : strictArrowOverMap p' u v w (by rw [SSet.const_comp, ha₀]) ≫
      retractComparisonOver p' i' a₀' = retractComparisonOver p' i a₀ ≫ zeroMap := by
    apply Over.OverMorphism.ext
    simp only [strictArrowOverMap, retractComparisonOver, zeroMap, Over.comp_left, Over.homMk_left]
    exact (strictArrowShapeRetractComparison_naturality p' u v w).symm
  have hRHS_comm : mapπ₀ (kanFiberMap (retractComparisonOver p' i' a₀')
        (b ≫ baseSectionsToLiftedXMap p E))
      (mapπ₀ (kanFiberMap (strictArrowOverMap p' u v w (by rw [SSet.const_comp, ha₀]))
        (b ≫ baseSectionsToLiftedXMap p E)) (coneFiberπ₀Equiv p E i a₀ Q b c)) =
      mapπ₀ (kanFiberMap zeroMap (b ≫ baseSectionsToLiftedXMap p E))
        (mapπ₀ (coneToZeroModelFiber p E i a₀ Q b) x) := by
    rw [← SSet.mapπ₀_comp_apply]
    have hK : kanFiberMap (strictArrowOverMap p' u v w (by rw [SSet.const_comp, ha₀]))
          (b ≫ baseSectionsToLiftedXMap p E) ≫
        kanFiberMap (retractComparisonOver p' i' a₀') (b ≫ baseSectionsToLiftedXMap p E) =
        kanFiberMap (retractComparisonOver p' i a₀) (b ≫ baseSectionsToLiftedXMap p E) ≫
        kanFiberMap zeroMap (b ≫ baseSectionsToLiftedXMap p E) := by
      change ((Over.pullback _).map _ ≫ (Over.pullback _).map _).left =
        ((Over.pullback _).map _ ≫ (Over.pullback _).map _).left
      rw [← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp, hRetNat]
    rw [hK, SSet.mapπ₀_comp_apply, ← hx, coneFiberπ₀Equiv_spec p E i a₀ Q b x]
  rw [hRHS_comm]
  -- Now compare `kanFiberMap toQ' b ≫ coneToZeroModelFiber Q'` with `kanFiberMap fromQ b` via `MidOver`!
  have hMidBase : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i') ≫ qMid =
      edgeDiagram (spacesEdgeOfHom p) (arrowShapeProj i') := by
    dsimp only [qMid]
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, Q.base_eq,
      edgeDiagram_precomp (spacesEdgeOfHom p) φ (arrowShapeMap_proj u v w)]
  have hMidOver_eq : (sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hMidBase ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i')).inv ≫
      sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
        (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i') ≫
      (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i')).hom) ≫
      strictArrowEval (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀') =
      MidOver.hom ≫ baseSectionsToLiftedXMap p E :=
    sectionSpaceConeToZero_over p E (isPullback_arrowShapeZero i') (SSet.const a₀') hMidBase
      (by rw [← SSet.const_comp]) hqMid_base
  let midToZero : kanFiber MidOver b ⟶
      kanFiber (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀'))
        (b ≫ baseSectionsToLiftedXMap p E) :=
    pullback.lift
      (pullback.fst MidOver.hom b ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hMidBase ≫
        (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i')).inv ≫
        sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
          (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i') ≫
        (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i')).hom)
      (pullback.snd MidOver.hom b)
      (by
        change (pullback.fst MidOver.hom b ≫ _) ≫
          strictArrowEval (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀') = _
        rw [Category.assoc, hMidOver_eq, ← Category.assoc, pullback.condition, Category.assoc])
  have hFstM : midToZero ≫
      pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀')).hom
        (b ≫ baseSectionsToLiftedXMap p E) =
      pullback.fst MidOver.hom b ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i')) hMidBase ≫
        (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i')).inv ≫
        sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
          (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i') ≫
        (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i')).hom :=
    pullback.lift_fst _ _ _
  have hSndM : midToZero ≫
      pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀')).hom
        (b ≫ baseSectionsToLiftedXMap p E) = pullback.snd MidOver.hom b :=
    pullback.lift_snd _ _ _
  have hL_eq : kanFiberMap toQ' b ≫ coneToZeroModelFiber p E i' a₀' Q' b =
      kanFiberMap toMid b ≫ midToZero := by
    have hFstQ' : coneToZeroModelFiber p E i' a₀' Q' b ≫
        pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀')).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst (coneSectionOver p i' a₀' Q').hom b ≫ coneToZeroModelMap p E i' Q' :=
      pullback.lift_fst _ _ _
    have hSndQ' : coneToZeroModelFiber p E i' a₀' Q' b ≫
        pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i') (SSet.const a₀')).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd (coneSectionOver p i' a₀' Q').hom b :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hFstQ', ← Category.assoc, kanFiberMap_fst, Category.assoc,
        Category.assoc, hFstM, ← Category.assoc (kanFiberMap toMid b), kanFiberMap_fst,
        Category.assoc]
      dsimp only [coneToZeroModelMap]
      have hC := congrArg (fun f ↦ pullback.fst MOver.hom b ≫ f ≫
        (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i')).inv ≫
        sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
          (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i') ≫
        (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i')).hom) hStrictComp.symm
      simpa only [Category.assoc] using hC
    · rw [Category.assoc, hSndQ', kanFiberMap_snd,
        Category.assoc, hSndM, kanFiberMap_snd]
  have hR_eq : kanFiberMap fromQ b ≫ midToZero =
      coneToZeroModelFiber p E i a₀ Q b ≫ kanFiberMap zeroMap (b ≫ baseSectionsToLiftedXMap p E) := by
    have hFstC : coneToZeroModelFiber p E i a₀ Q b ≫
        pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst (coneSectionOver p i a₀ Q).hom b ≫ coneToZeroModelMap p E i Q :=
      pullback.lift_fst _ _ _
    have hSndC : coneToZeroModelFiber p E i a₀ Q b ≫
        pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd (coneSectionOver p i a₀ Q).hom b :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hFstM, ← Category.assoc, kanFiberMap_fst, Category.assoc,
        Category.assoc, kanFiberMap_fst, ← Category.assoc (coneToZeroModelFiber p E i a₀ Q b),
        hFstC, Category.assoc]
      have hC := congrArg (pullback.fst (coneSectionOver p i a₀ Q).hom b ≫ ·) hFromQ_strict
      simpa only [Category.assoc] using hC
    · rw [Category.assoc, hSndM, kanFiberMap_snd,
        Category.assoc, kanFiberMap_snd, hSndC]
  calc mapπ₀ (coneToZeroModelFiber p E i' a₀' Q' b) (mapπ₀ (kanFiberMap toQ' b) z)
      = mapπ₀ (kanFiberMap toQ' b ≫ coneToZeroModelFiber p E i' a₀' Q' b) z :=
          (SSet.mapπ₀_comp_apply _ _ z).symm
    _ = mapπ₀ (kanFiberMap toMid b ≫ midToZero) z := by rw [hL_eq]
    _ = mapπ₀ midToZero (mapπ₀ (kanFiberMap toMid b) z) := SSet.mapπ₀_comp_apply _ _ z
    _ = mapπ₀ midToZero (mapπ₀ (kanFiberMap fromQ b) x) := by rw [hz]
    _ = mapπ₀ (kanFiberMap fromQ b ≫ midToZero) x := (SSet.mapπ₀_comp_apply _ _ x).symm
    _ = mapπ₀ (coneToZeroModelFiber p E i a₀ Q b ≫
          kanFiberMap zeroMap (b ≫ baseSectionsToLiftedXMap p E)) x := by rw [hR_eq]
    _ = mapπ₀ (kanFiberMap zeroMap (b ≫ baseSectionsToLiftedXMap p E))
          (mapπ₀ (coneToZeroModelFiber p E i a₀ Q b) x) := SSet.mapπ₀_comp_apply _ _ x

set_option maxHeartbeats 1200000 in
/-- **Basepoint compatibility of `coneFiberπ₀Equiv`**: the cone basepoint `Q.basePointEdge`
corresponds under `coneFiberπ₀Equiv` to the strict Kan basepoint `strictArrowPoint`. -/
theorem coneFiberπ₀Equiv_basePoint (E : ArrowFiberEquivalence (spacesEdgeOfHom p))
    {A B : SSet.{u + 1}} (i : A ⟶ B) (a₀ : A _⦋0⦌)
    [Fibration (strictArrowOver (liftedSpacesHom p) i (SSet.const a₀)).hom]
    (Q : EdgeLimitCone (spacesEdgeOfHom p) (arrowShapeProj i))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X))
    (pt₀ : π₀ (pointSliceFiber (overcategoryVertex (Edge.id (spaces.ofKan X))) b)) :
    coneFiberπ₀Equiv p E i a₀ Q b
      (fiberπ₀Map (Q.basePointEdge ((arrowShapeZero i).app (op ⦋0⦌) a₀)
        (arrowShapeProj_zero_app i a₀)) b pt₀) =
    π₀.mk (kanFiberBasepoint (strictArrowPoint (liftedSpacesHom p) i (SSet.const a₀))
      (b ≫ baseSectionsToLiftedXMap p E)) := by
  let e := spacesEdgeOfHom p
  let π_e := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm e.edge)
  let p' := liftedSpacesHom p
  let v₀ := (arrowShapeZero i).app (op ⦋0⦌) a₀
  let : (spaces.vertexEquiv (spaces.ofKan X)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : (spaces.vertexEquiv (spaces.ofKan Y)).obj.KanComplex := (spaces.vertexEquiv _).property
  let : Fibration p' := fibration_liftedSpacesHom p
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (edgeDiagram e (arrowShapeProj i))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  -- Extract representing edge `e_bp` from `constEdgeCone e (arrowShapeProj i)` to `Q.cone`.
  let cConst := coneSliceVertex (constEdgeCone e (arrowShapeProj i)) (inr_constEdgeCone e _)
  let cQ := coneSliceVertex Q.cone Q.base_eq
  let uHom := (isTerminal_coneSliceVertex Q.base_eq Q.isLimit).some.from (HomotopyCategory.mk cConst)
  obtain ⟨e_bpRaw, he_bpRaw⟩ := exists_edge_of_homotopyCategory_hom uHom
  let e_bp : Edge cConst cQ := e_bpRaw
  let R_v0 := simplicialOvercategoryRestrict (SSet.const v₀ : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i)
    (const_edgeDiagram_eq e v₀ (arrowShapeProj_zero_app i a₀))
  have hConstEval : R_v0.app (op ⦋0⦌) cConst = overcategoryVertex (Edge.id (spaces.ofKan X)) :=
    edgeConeEval_constEdgeCone e v₀ (arrowShapeProj_zero_app i a₀)
  let m_bp : Edge (overcategoryVertex (Edge.id (spaces.ofKan X)))
      (Q.eval v₀ (arrowShapeProj_zero_app i a₀)) :=
    (e_bp.map R_v0).ofEq hConstEval rfl
  have hm_eq : homMk (Q.basePointEdge v₀ (arrowShapeProj_zero_app i a₀)) = homMk m_bp := by
    rw [EdgeLimitCone.homMk_basePointEdge]
    dsimp only [EdgeLimitCone.basePointHom, edgeConeBasePoint]
    change eqToHom (congrArg HomotopyCategory.mk hConstEval.symm) ≫
        (mapHomotopyCategory R_v0).map uHom = homMk m_bp
    rw [← he_bpRaw]
    have key : ∀ {a b : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
          (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌} (hab : a = b)
        (g : Edge a (Q.eval v₀ (arrowShapeProj_zero_app i a₀))),
        eqToHom (congrArg HomotopyCategory.mk hab.symm) ≫ homMk g = homMk (g.ofEq hab rfl) := by
      rintro a _ rfl g; rw [eqToHom_refl, Category.id_comp]; rfl
    exact key hConstEval (e_bp.map R_v0)
  rw [fiberπ₀Map_eq_of_homMk_eq hm_eq b]
  -- Unpack `H : Δ[1] ★ arrowShape i ⟶ spaces.{u}` classified by `e_bp`.
  let H : simplicialJoin (Δ[1] : SSet.{u + 1}) (arrowShape i) ⟶ spaces.{u} :=
    (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i)) Δ[1]
      (SSet.yonedaEquiv.symm e_bp.edge)).val
  have hH_inr : simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i) ≫ H =
      edgeDiagram e (arrowShapeProj i) :=
    (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i)) Δ[1]
      (SSet.yonedaEquiv.symm e_bp.edge)).property
  have hH_src : simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i)) ≫ H =
      constEdgeCone e (arrowShapeProj i) := by
    have h1 : (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i)) Δ[0]
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_bp.edge)).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i)) ≫ H :=
      simplicialOvercategoryHomEquiv_naturality _ _ _
    have hD1 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e_bp.edge =
        SSet.yonedaEquiv.symm cConst := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_bp.src_eq
    rw [← h1, hD1, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [cConst, coneSliceVertex]; rw [Equiv.apply_symm_apply]
  have hH_tgt : simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i)) ≫ H =
      Q.cone := by
    have h0 : (simplicialOvercategoryHomEquiv (edgeDiagram e (arrowShapeProj i)) Δ[0]
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_bp.edge)).val =
        simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i)) ≫ H :=
      simplicialOvercategoryHomEquiv_naturality _ _ _
    have hD0 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e_bp.edge =
        SSet.yonedaEquiv.symm cQ := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact e_bp.tgt_eq
    rw [← h0, hD0, ← simplicialOvercategoryVertexEquiv_apply_val]
    dsimp only [cQ, coneSliceVertex]; rw [Equiv.apply_symm_apply]
  have hH_edge : ((simplicialJoinStdIso 1 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v₀)) ≫ H =
      edgeSimplexInSpaces m_bp := by
    dsimp only [edgeSimplexInSpaces]
    have hEd : (SSet.yonedaEquiv.symm m_bp.edge : (Δ[1] : SSet.{u + 1}) ⟶ _) =
        SSet.yonedaEquiv.symm e_bp.edge ≫ R_v0 := (SSet.yonedaEquiv_symm_comp e_bp.edge R_v0).symm
    rw [hEd, simplicialOvercategoryHomEquiv_restrict, Category.assoc]
  -- `constEdgeCone e (arrowShapeProj i)` factors through `collapseConeMap ≫ e.edge : Δ[0] ★ Δ[1] ⟶ spaces.{u}`.
  let qCol : simplicialJoin (Δ[0] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    collapseConeMap ≫ SSet.yonedaEquiv.symm e.edge
  have hqCol_base : (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) ≫ qCol =
      SSet.const (spaces.ofKan X) := by
    dsimp only [qCol]
    rw [Category.assoc, ← Category.assoc (simplicialJoinInr _ _), inr_collapseConeMap, Category.id_comp,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have hqConst_base : ((SSet.const v₀ : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i) ≫
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) ≫
      constEdgeCone e (arrowShapeProj i) = SSet.const (spaces.ofKan X) := by
    rw [Category.assoc, inr_constEdgeCone, const_edgeDiagram_eq e v₀ (arrowShapeProj_zero_app i a₀)]
  have hH_base : ((SSet.const v₀ : (Δ[0] : SSet.{u + 1}) ⟶ arrowShape i) ≫
      simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i)) ≫ H =
      SSet.const (spaces.ofKan X) := by
    rw [Category.assoc, hH_inr, const_edgeDiagram_eq e v₀ (arrowShapeProj_zero_app i a₀)]
  let ColOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) hqCol_base)
  let ConstOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (SSet.const v₀ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hqConst_base)
  let MOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u}
      (SSet.const v₀ ≫ simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i)) hH_base)
  have hFibCol : Fibration ColOver.hom := by
    have : Mono (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hqCol_base
  have hFibConst : Fibration ConstOver.hom := by
    have : Mono (SSet.const v₀ ≫ simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hqConst_base
  have hFibM : Fibration MOver.hom := by
    have : Mono (SSet.const v₀ ≫ simplicialJoinInr (Δ[1] : SSet.{u + 1}) (arrowShape i)) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hH_base
  let fromCol : ColOver ⟶ ConstOver :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeProj i)) rfl) (by
      dsimp only [ColOver, ConstOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, ← Category.assoc, SSet.const_comp,
        arrowShapeProj_zero_app i a₀, stdSimplex.δ_one_eq_const])
  let toConst : MOver ⟶ ConstOver :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i))) hH_src) (by
      dsimp only [MOver, ConstOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
  let toQ : MOver ⟶ coneSectionOver p i a₀ Q :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i))) hH_tgt) (by
      dsimp only [MOver, coneSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, simplicialJoinInr_naturality, Category.id_comp])
  let toEdge : MOver ⟶ edgeSectionOver m_bp :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      ((simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u + 1}) ×ₘ SSet.const v₀)) hH_edge) (by
      dsimp only [MOver, edgeSectionOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      have h2 : (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3)) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[2]) ≫
          (simplicialJoinStdIso 1 0).inv = simplicialJoinInr (Δ[1] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h2, simplicialJoinInr_naturality])
  have hConstEdgeEq : ((simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀)) ≫
      constEdgeCone e (arrowShapeProj i) =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X)
        (overcategoryVertex (Edge.id (spaces.ofKan X)))).edge := by
    have hV := simplicialOvercategoryVertexEquiv_overcategoryVertex
      (overVertexEdgeStruct (spaces.ofKan X) (overcategoryVertex (Edge.id (spaces.ofKan X))))
    rw [overcategoryVertex_overVertexEdgeStruct,
      simplicialOvercategoryVertexEquiv_overcategoryVertex] at hV
    rw [Category.assoc, constEdgeCone, ← Category.assoc (simplicialJoinBifunctor.map _),
      ← Functor.map_comp, prod_comp, Category.id_comp, SSet.const_comp,
      arrowShapeProj_zero_app i a₀, leg_zero_collapseConeMap_assoc, const_zero_comp_edge,
      Iso.inv_hom_id_assoc]
    have hId : SSet.yonedaEquiv.symm (Edge.id (spaces.ofKan X)).edge = SSet.const (spaces.ofKan X) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) _,
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
    have hV' := congrArg (fun g ↦ (simplicialJoinStdIso 0 0).inv ≫ g) hV
    simp only [Iso.inv_hom_id_assoc] at hV'
    rw [← hV', hId]
  let constToVertex : ConstOver ⟶ pointSliceFiberOver (overcategoryVertex (Edge.id (spaces.ofKan X))) :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u}
      ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀)) hConstEdgeEq) (by
      dsimp only [ConstOver, pointSliceFiberOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, h0, simplicialJoinInr_naturality])
  -- Both `fromCol ≫ constToVertex` and `toConst` are WeakEquivalences (by 2-out-of-3 against `inl`!).
  have hColVertWe : WeakEquivalence (fromCol ≫ constToVertex).left := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ ((simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ SSet.const v₀)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeProj i) =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] := by
      have hL : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
          simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
        rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
        apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
      rw [← Category.assoc, ← Category.assoc, hL, simplicialJoinInl_naturality, Category.id_comp,
        simplicialJoinInl_naturality, Category.id_comp]
    have hq1 : stdSimplex.δ (1 : Fin 2) ≫
        SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X)
          (overcategoryVertex (Edge.id (spaces.ofKan X)))).edge = SSet.const (spaces.ofKan X) := by
      rw [(overVertexEdgeStruct _ _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        simplicialOvercategoryProjection_overcategoryVertex]
    have hq2 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] ≫ qCol = SSet.const (spaces.ofKan X) := by
      dsimp only [qCol]; rw [inl_collapseConeMap_assoc, const_zero_comp_edge]
    have hW1 : WeakEquivalence (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) hq1) := by
      have hLA : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
        rw [stdSimplex.δ_one_eq_const]
        exact (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex_stdSimplex 1)
      exact weakEquivalence_sectionSpaceRestrictTo_leftAnodyne hLA spacesProj.{u}
        (leftFibrations_fixedSourceArrowsTarget _) hq1
    have hW2 := weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_simplicialJoinInl_point' (Δ[1] : SSet.{u + 1})) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hq2
    have hFac : (fromCol ≫ constToVertex).left ≫
        sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) hq1 =
        sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1]) hq2 := by
      simp only [fromCol, constToVertex, Over.comp_left, Over.homMk_left]
      rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
      exact sectionSpaceRestrictTo_congr spacesProj.{u} (by simpa only [Category.assoc] using h1) _ _
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hW1) (hFac ▸ (weakEquivalence_iff _).1 hW2))
  have hWeToConst : WeakEquivalence toConst.left := by
    have hCompInl : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i) ≫
        simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i)) =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i) :=
      simplicialJoinInl_naturality _ _
    have hqC : simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i) ≫
        constEdgeCone e (arrowShapeProj i) = SSet.const (spaces.ofKan X) := inl_constEdgeCone e _
    have hqH : (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i)) ≫ H =
        SSet.const (spaces.ofKan X) := by
      rw [← hCompInl, Category.assoc, hH_src, hqC]
    have hW1 := weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_simplicialJoinInl_point' (arrowShape i)) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hqC
    have hW2 := weakEquivalence_sectionSpaceRestrictTo_leftAnodyne
      (isLeftAnodyne_δ_one_joinInl (arrowShape i)) spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) hqH
    have hFac : toConst.left ≫ sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i)) hqC =
        sectionSpaceRestrictTo spacesProj.{u}
          (stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{u + 1}) (arrowShape i)) hqH := by
      change sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i))) hH_src ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (arrowShape i)) hqC = _
      rw [sectionSpaceRestrictTo_comp_eq]
      exact sectionSpaceRestrictTo_congr spacesProj.{u} hCompInl _ _
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hW1) (hFac ▸ (weakEquivalence_iff _).1 hW2))
  -- Lift `pt₀` to `x ∈ π₀ (kanFiber ColOver b)` and then to `z ∈ π₀ (kanFiber MOver b)`.
  let : Fibration ColOver.hom := hFibCol
  let : Fibration ConstOver.hom := hFibConst
  let : Fibration MOver.hom := hFibM
  let : WeakEquivalence (fromCol ≫ constToVertex).left := hColVertWe
  let : WeakEquivalence (kanFiberMap (fromCol ≫ constToVertex) b) :=
    weakEquivalence_kanFiberMap (fromCol ≫ constToVertex) b
  obtain ⟨x, hx⟩ := (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (fromCol ≫ constToVertex) b)).2 pt₀
  let : WeakEquivalence toConst.left := hWeToConst
  let : WeakEquivalence (kanFiberMap toConst b) :=
    weakEquivalence_kanFiberMap toConst b
  obtain ⟨z, hz⟩ := (bijective_mapπ₀_of_weakEquivalence (kanFiberMap toConst b)).2
    (mapπ₀ (kanFiberMap fromCol b) x)
  have hFibComp {U V W' : Over (spacesBaseSections (spaces.ofKan X))}
      (f₁ : U ⟶ V) (f₂ : V ⟶ W') (t : π₀ (kanFiber U b)) :
      mapπ₀ (kanFiberMap f₂ b) (mapπ₀ (kanFiberMap f₁ b) t) = mapπ₀ (kanFiberMap (f₁ ≫ f₂) b) t := by
    rw [← SSet.mapπ₀_comp_apply]; congr 1
    change ((Over.pullback b).map f₁ ≫ (Over.pullback b).map f₂).left = _
    rw [← CategoryTheory.Functor.map_comp]
  have hToEdge_src : toEdge ≫ edgeSectionSrcMap m_bp = toConst ≫ constToVertex := by
    apply Over.OverMorphism.ext
    simp only [toEdge, edgeSectionSrcMap, toConst, constToVertex, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    apply sectionSpaceRestrictTo_congr spacesProj.{u}
    rw [← Category.assoc]
    erw [joinStdIso_face_left (1 : Fin 2)]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have hToEdge_tgt : toEdge ≫ edgeSectionTgtMap m_bp = toQ ≫ coneToVertexOver p i a₀ Q := by
    apply Over.OverMorphism.ext
    simp only [toEdge, edgeSectionTgtMap, toQ, coneToVertexOver, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
    apply sectionSpaceRestrictTo_congr spacesProj.{u}
    rw [← Category.assoc]
    erw [joinStdIso_face_left (0 : Fin 2)]
    rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
      Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  have hSrcZ : mapπ₀ (kanFiberMap (edgeSectionSrcMap m_bp) b) (mapπ₀ (kanFiberMap toEdge b) z) = pt₀ := by
    rw [hFibComp, hToEdge_src, ← hFibComp, hz, hFibComp, hx]
  have hFiberM : fiberπ₀Map m_bp b pt₀ =
      mapπ₀ (kanFiberMap (coneToVertexOver p i a₀ Q) b) (mapπ₀ (kanFiberMap toQ b) z) := by
    rw [← hSrcZ, fiberπ₀Map_apply, hFibComp, hToEdge_tgt, ← hFibComp]
  -- Reduce via `retractComparisonOver p' i a₀` (bijective on `π₀` of fibers).
  let : WeakEquivalence (kanFiberMap (retractComparisonOver p' i a₀)
      (b ≫ baseSectionsToLiftedXMap p E)) :=
    weakEquivalence_kanFiberMap_retractComparisonOver p' i a₀ _
  apply (bijective_mapπ₀_of_weakEquivalence
    (kanFiberMap (retractComparisonOver p' i a₀) (b ≫ baseSectionsToLiftedXMap p E))).1
  rw [hFiberM, coneFiberπ₀Equiv_spec p E i a₀ Q b (mapπ₀ (kanFiberMap toQ b) z)]
  -- Both sides factor through `P_id := strictArrowOver p' (stdSimplex.δ 1) (𝟙 Δ[0])`,
  -- whose fiber over `b ≫ baseSectionsToLiftedXMap p E` has `Subsingleton (π₀ _)`!
  let P_id := strictArrowOver (liftedSpacesHom p) (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u + 1}))
  have hPbId : IsPullback (stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1}))
      (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.δ (1 : Fin 2)) := by
    have hI : stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1}) = 𝟙 (Δ[0] : SSet.{u + 1}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hI]
    exact IsPullback.of_vert_isIso ⟨by simp⟩
  let projToZero : P_id ⟶ strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) :=
    strictArrowOverMap (liftedSpacesHom p) (stdSimplex.isTerminalObj₀.from A) (arrowShapeProj i)
      (by rw [arrowShapeZero_proj, stdSimplex.δ_one_eq_const, SSet.comp_const])
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
  -- Step 1: `strictArrowPoint (liftedSpacesHom p) (δ 1) (𝟙 Δ[0]) ≫ projToZero = strictArrowPoint ... ≫ retractComparisonOver`!
  have hPtFactor : strictArrowPoint (liftedSpacesHom p) (stdSimplex.δ (1 : Fin 2)) (𝟙 (Δ[0] : SSet.{u + 1})) ≫ projToZero =
      strictArrowPoint (liftedSpacesHom p) i (SSet.const a₀) ≫ retractComparisonOver (liftedSpacesHom p) i a₀ := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [strictArrowPoint, projToZero, retractComparisonOver, strictArrowOverMap,
        Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc,
        strictArrowShapeMap_fst, strictArrowShapeRetractComparison_fst]
      rw [constantFamily_pre']
    · simp only [strictArrowPoint, projToZero, retractComparisonOver, strictArrowOverMap,
        Over.comp_left, Over.homMk_left, Category.assoc, pullback.lift_snd_assoc,
        strictArrowShapeMap_snd, strictArrowShapeRetractComparison_snd]
      rw [constantFamily_pre', constantFamily_pre']
  -- Step 2: `P_id.hom` is a trivial Kan fibration, hence `kanFiber P_id _` has `Subsingleton (π₀ _)`.
  have hSubId : Subsingleton (π₀ (kanFiber P_id (b ≫ baseSectionsToLiftedXMap p E))) := by
    have hLA : SSet.anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
      rw [stdSimplex.δ_one_eq_const]
      exact leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex_stdSimplex 1)
    have hPreRLP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app
          ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan Y)).obj)) :=
      SSet.anodyneExtensions.rlp_pre hLA
    have hFstRLP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
        (pullback.fst ((ihom (Δ[0] : SSet.{u + 1})).map p')
          ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app _)) :=
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.of_isPullback
        (IsPullback.of_hasPullback ((ihom (Δ[0] : SSet.{u + 1})).map p')
          ((MonoidalClosed.pre (stdSimplex.δ (1 : Fin 2))).app _)).flip hPreRLP
    have hHomRLP : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp P_id.hom := by
      dsimp only [P_id, strictArrowOver, Over.mk_hom, strictArrowEval]
      rw [MonoidalClosed.pre_id, NatTrans.id_app, Category.id_comp]
      exact (MorphismProperty.monomorphisms SSet.{u + 1}).rlp.comp_mem _ _ hFstRLP
        ((MorphismProperty.monomorphisms SSet.{u + 1}).rlp.of_isIso _)
    let : HasLiftingProperty (boundary.{u + 1} 0).ι P_id.hom :=
      hHomRLP (boundary.{u + 1} 0).ι (inferInstance : Mono _)
    let : HasLiftingProperty (boundary.{u + 1} 1).ι P_id.hom :=
      hHomRLP (boundary.{u + 1} 1).ι (inferInstance : Mono _)
    exact (connected_fibers_of_hasLiftingProperty_boundary_zero_one P_id.hom
      (b ≫ baseSectionsToLiftedXMap p E)).2
  -- Step 3: `kanFiberMap toQ b ≫ coneToZeroModelFiber Q` factors through `kanFiberMap projToZero x₀`!
  have hInrConst : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i) ≫
      constEdgeCone e (arrowShapeProj i) = edgeDiagram (spacesEdgeOfHom p) (arrowShapeProj i) :=
    inr_constEdgeCone (spacesEdgeOfHom p) (arrowShapeProj i)
  let colToIdMap : ColOver.left ⟶ P_id.left :=
    sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1])
      (by dsimp only [qCol]; rw [inr_collapseConeMap_assoc]; exact (Category.id_comp _).symm) ≫
    (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm e.edge) (𝟙 (Δ[1] : SSet.{u + 1}))).inv ≫
    sectionSpacePostcompose π_e (arrowFiberProj p') E.hom.left E.hom.w (𝟙 (Δ[1] : SSet.{u + 1})) ≫
    (sectionSpaceArrowFiberIso p' hPbId).hom
  have hColToId_over : colToIdMap ≫ P_id.hom = ColOver.hom ≫ baseSectionsToLiftedXMap p E :=
    sectionSpaceConeToZero_over p E hPbId (𝟙 (Δ[0] : SSet.{u + 1}))
      (by dsimp only [qCol]; rw [inr_collapseConeMap_assoc]; exact (Category.id_comp _).symm)
      (by rw [Category.id_comp]) hqCol_base
  let colToIdFib : kanFiber ColOver b ⟶ kanFiber P_id (b ≫ baseSectionsToLiftedXMap p E) :=
    pullback.lift (pullback.fst ColOver.hom b ≫ colToIdMap) (pullback.snd ColOver.hom b) (by
      rw [Category.assoc, hColToId_over, ← Category.assoc, pullback.condition, Category.assoc])
  have hConstOver_eq : (sectionSpaceRestrictTo spacesProj.{u}
        (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
      (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
      sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
        (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
      (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom) ≫
      strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) =
      ConstOver.hom ≫ baseSectionsToLiftedXMap p E :=
    sectionSpaceConeToZero_over p E (isPullback_arrowShapeZero i) (SSet.const a₀)
      hInrConst (by rw [← SSet.const_comp]) hqConst_base
  let constToZero : kanFiber ConstOver b ⟶
      kanFiber (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀))
        (b ≫ baseSectionsToLiftedXMap p E) :=
    pullback.lift
      (pullback.fst ConstOver.hom b ≫
        sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
        (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
        sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
          (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
        (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom)
      (pullback.snd ConstOver.hom b)
      (by
        change (pullback.fst ConstOver.hom b ≫ _) ≫
          strictArrowEval (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀) = _
        rw [Category.assoc, hConstOver_eq, ← Category.assoc, pullback.condition, Category.assoc])
  have hToQ_eq : kanFiberMap toQ b ≫ coneToZeroModelFiber p E i a₀ Q b =
      kanFiberMap toConst b ≫ constToZero := by
    have hFst1 : coneToZeroModelFiber p E i a₀ Q b ≫
        pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst (coneSectionOver p i a₀ Q).hom b ≫ coneToZeroModelMap p E i Q :=
      pullback.lift_fst _ _ _
    have hSnd1 : coneToZeroModelFiber p E i a₀ Q b ≫
        pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd (coneSectionOver p i a₀ Q).hom b :=
      pullback.lift_snd _ _ _
    have hFst2 : constToZero ≫
        pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst ConstOver.hom b ≫
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
          (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
          sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
            (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
          (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom :=
      pullback.lift_fst _ _ _
    have hSnd2 : constToZero ≫
        pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd ConstOver.hom b :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hFst1, ← Category.assoc, kanFiberMap_fst, Category.assoc,
        Category.assoc, hFst2, ← Category.assoc (kanFiberMap toConst b), kanFiberMap_fst,
        Category.assoc]
      dsimp only [coneToZeroModelMap]
      have hRes : toQ.left ≫ sectionSpaceRestrictTo spacesProj.{u}
          (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) Q.base_eq =
          toConst.left ≫ sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst := by
        change sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (arrowShape i))) hH_tgt ≫ _ =
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (arrowShape i))) hH_src ≫ _
        rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
        apply sectionSpaceRestrictTo_congr spacesProj.{u}
        rw [simplicialJoinInr_naturality, simplicialJoinInr_naturality]
      simpa only [Category.assoc] using congrArg (fun f ↦ pullback.fst MOver.hom b ≫ f ≫
        (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
        sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
          (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
        (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom) hRes
    · rw [Category.assoc, hSnd1, kanFiberMap_snd,
        Category.assoc, hSnd2, kanFiberMap_snd]
  have hCol_eq : kanFiberMap fromCol b ≫ constToZero =
      colToIdFib ≫ kanFiberMap projToZero (b ≫ baseSectionsToLiftedXMap p E) := by
    have hFstC : constToZero ≫
        pullback.fst (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst ConstOver.hom b ≫
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
          (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
          sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
            (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
          (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom :=
      pullback.lift_fst _ _ _
    have hSndC : constToZero ≫
        pullback.snd (strictArrowOver (liftedSpacesHom p) (arrowShapeZero i) (SSet.const a₀)).hom
          (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd ConstOver.hom b :=
      pullback.lift_snd _ _ _
    have hFstId : colToIdFib ≫ pullback.fst P_id.hom (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.fst ColOver.hom b ≫ colToIdMap :=
      pullback.lift_fst _ _ _
    have hSndId : colToIdFib ≫ pullback.snd P_id.hom (b ≫ baseSectionsToLiftedXMap p E) =
        pullback.snd ColOver.hom b :=
      pullback.lift_snd _ _ _
    apply pullback.hom_ext
    · rw [Category.assoc, hFstC, ← Category.assoc, kanFiberMap_fst, Category.assoc,
        Category.assoc, kanFiberMap_fst, ← Category.assoc colToIdFib, hFstId, Category.assoc]
      have hFromCol_eq : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeProj i) ≫ qCol =
          constEdgeCone e (arrowShapeProj i) := rfl
      have hColInr : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] ≫ qCol =
          𝟙 (Δ[1] : SSet.{u + 1}) ≫ SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge := by
        dsimp only [qCol]; rw [inr_collapseConeMap_assoc]; exact (Category.id_comp _).symm
      have hRes : fromCol.left ≫
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst =
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1]) hColInr ≫
          sectionSpaceRestrictTo spacesProj.{u} (arrowShapeProj i) (by rw [Category.id_comp]) := by
        change sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ arrowShapeProj i)) hFromCol_eq ≫ _ = _
        rw [sectionSpaceRestrictTo_comp_eq, sectionSpaceRestrictTo_comp_eq]
        exact sectionSpaceRestrictTo_congr spacesProj.{u}
          (simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u + 1})) (arrowShapeProj i)) _ _
      have hStep : fromCol.left ≫
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
          (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
          sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
            (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
          (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom =
          colToIdMap ≫ projToZero.left := by
        change fromCol.left ≫
          sectionSpaceRestrictTo spacesProj.{u}
            (simplicialJoinInr (Δ[0] : SSet.{u + 1}) (arrowShape i)) hInrConst ≫
          (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (arrowShapeProj i)).inv ≫
          sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
            (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (arrowShapeProj i) ≫
          (sectionSpaceArrowFiberIso (liftedSpacesHom p) (isPullback_arrowShapeZero i)).hom =
          (sectionSpaceRestrictTo spacesProj.{u} (simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1])
            (by dsimp only [qCol]; rw [inr_collapseConeMap_assoc]; exact (Category.id_comp _).symm) ≫
          (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge) (𝟙 (Δ[1] : SSet.{u + 1}))).inv ≫
          sectionSpacePostcompose (pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge))
            (arrowFiberProj (liftedSpacesHom p)) E.hom.left E.hom.w (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          (sectionSpaceArrowFiberIso (liftedSpacesHom p) hPbId).hom) ≫
          strictArrowShapeMap (liftedSpacesHom p) (stdSimplex.isTerminalObj₀.from A) (arrowShapeProj i)
            (by rw [arrowShapeZero_proj, stdSimplex.δ_one_eq_const, SSet.comp_const])
        rw [← Category.assoc, ← Category.assoc, ← Category.assoc, hRes]
        simp only [Category.assoc]
        rw [← Category.assoc (sectionSpaceRestrictTo spacesProj.{u} (arrowShapeProj i) _),
          sectionSpaceRestrictTo_pullbackIso_inv spacesProj.{u} (SSet.yonedaEquiv.symm (spacesEdgeOfHom p).edge)
            (arrowShapeProj i) (Category.comp_id _),
          Category.assoc, ← Category.assoc (sectionSpaceRestrictTo (pullback.snd spacesProj.{u} _) (arrowShapeProj i) _),
          sectionSpacePostcompose_restrictTo (pullback.snd spacesProj.{u} _) (arrowFiberProj (liftedSpacesHom p))
            E.hom.left E.hom.w (arrowShapeProj i) (Category.comp_id _),
          Category.assoc,
          sectionSpaceArrowFiberIso_naturality (liftedSpacesHom p) hPbId (isPullback_arrowShapeZero i)
            (stdSimplex.isTerminalObj₀.from A) (arrowShapeProj i) (Category.comp_id _)
            (by rw [arrowShapeZero_proj, stdSimplex.δ_one_eq_const, SSet.comp_const])]
        rfl
      simpa only [Category.assoc] using congrArg (pullback.fst ColOver.hom b ≫ ·) hStep
    · rw [Category.assoc, hSndC, kanFiberMap_snd,
        Category.assoc, kanFiberMap_snd, hSndId]
  -- Conclude using `Subsingleton.elim` on `π₀ (kanFiber P_id _)`!
  have hBasept : mapπ₀ (kanFiberMap (retractComparisonOver (liftedSpacesHom p) i a₀)
        (b ≫ baseSectionsToLiftedXMap p E))
      (π₀.mk (kanFiberBasepoint (strictArrowPoint (liftedSpacesHom p) i (SSet.const a₀))
        (b ≫ baseSectionsToLiftedXMap p E))) =
      mapπ₀ (kanFiberMap projToZero (b ≫ baseSectionsToLiftedXMap p E))
        (π₀.mk (kanFiberBasepoint (strictArrowPoint (liftedSpacesHom p) (stdSimplex.δ (1 : Fin 2))
          (𝟙 (Δ[0] : SSet.{u + 1}))) (b ≫ baseSectionsToLiftedXMap p E))) := by
    rw [mapπ₀_mk, mapπ₀_mk, kanFiberMap_basepoint _ _ _ hPtFactor.symm,
      kanFiberMap_basepoint _ _ _ rfl]
  rw [hBasept]
  calc mapπ₀ (coneToZeroModelFiber p E i a₀ Q b) (mapπ₀ (kanFiberMap toQ b) z)
      = mapπ₀ (kanFiberMap toQ b ≫ coneToZeroModelFiber p E i a₀ Q b) z :=
          (SSet.mapπ₀_comp_apply _ _ z).symm
    _ = mapπ₀ (kanFiberMap toConst b ≫ constToZero) z := by rw [hToQ_eq]
    _ = mapπ₀ constToZero (mapπ₀ (kanFiberMap toConst b) z) := SSet.mapπ₀_comp_apply _ _ z
    _ = mapπ₀ constToZero (mapπ₀ (kanFiberMap fromCol b) x) := by rw [hz]
    _ = mapπ₀ (kanFiberMap fromCol b ≫ constToZero) x := (SSet.mapπ₀_comp_apply _ _ x).symm
    _ = mapπ₀ (colToIdFib ≫ kanFiberMap projToZero (b ≫ baseSectionsToLiftedXMap p E)) x := by
          rw [hCol_eq]
    _ = mapπ₀ (kanFiberMap projToZero (b ≫ baseSectionsToLiftedXMap p E))
          (mapπ₀ colToIdFib x) := SSet.mapπ₀_comp_apply _ _ x
    _ = mapπ₀ (kanFiberMap projToZero (b ≫ baseSectionsToLiftedXMap p E))
          (π₀.mk (kanFiberBasepoint (strictArrowPoint (liftedSpacesHom p) (stdSimplex.δ (1 : Fin 2))
            (𝟙 (Δ[0] : SSet.{u + 1}))) (b ≫ baseSectionsToLiftedXMap p E))) :=
          congrArg _ (hSubId.elim _ _)

end ConeFiberEquiv

/-! ### Section 3: Fibrewise `π₀` invariance of `0`-truncations in `pointSlice spaces.{u} x` -/

section ZeroTruncationFiberInvariance

/-- A Kan fibration between Kan complexes whose fibres are all nonempty and path-connected induces
a bijection on `π₀`. -/
theorem bijective_mapπ₀_of_fibration_connected_fibers {E B : SSet.{v}} [E.KanComplex] [B.KanComplex]
    (q : E ⟶ B) [Fibration q]
    (hFib : ∀ y : (Δ[0] : SSet.{v}) ⟶ B,
      Nonempty ((kanFiber (Over.mk q) y) _⦋0⦌) ∧ Subsingleton (π₀ (kanFiber (Over.mk q) y))) :
    Function.Bijective (mapπ₀ q) := by
  have hSameFiber : ∀ (y : B _⦋0⦌) (e₁ e₂ : E _⦋0⦌),
      q.app (op ⦋0⦌) e₁ = y → q.app (op ⦋0⦌) e₂ = y → π₀.mk e₁ = π₀.mk e₂ := by
    intro y e₁ e₂ h1 h2
    let f₁ : (kanFiber (Over.mk q) (SSet.const y)) _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.const e₁) (𝟙 (Δ[0] : SSet.{v})) (by
        dsimp only [Over.mk_hom]; rw [Category.id_comp, SSet.const_comp]; exact congrArg SSet.const h1))
    let f₂ : (kanFiber (Over.mk q) (SSet.const y)) _⦋0⦌ := SSet.yonedaEquiv
      (pullback.lift (SSet.const e₂) (𝟙 (Δ[0] : SSet.{v})) (by
        dsimp only [Over.mk_hom]; rw [Category.id_comp, SSet.const_comp]; exact congrArg SSet.const h2))
    have hSub := (hFib (SSet.const y)).2
    have hMapEq := congrArg (mapπ₀ (pullback.fst (Over.mk q).hom (SSet.const y)))
      (Subsingleton.elim (π₀.mk f₁) (π₀.mk f₂))
    have hf₁ : (pullback.fst (Over.mk q).hom (SSet.const y)).app (op ⦋0⦌) f₁ = e₁ :=
      (SSet.yonedaEquiv_comp (pullback.lift (SSet.const e₁) (𝟙 (Δ[0] : SSet.{v})) _)
        (pullback.fst (Over.mk q).hom (SSet.const y))).symm.trans
        (by rw [pullback.lift_fst, SSet.yonedaEquiv_const])
    have hf₂ : (pullback.fst (Over.mk q).hom (SSet.const y)).app (op ⦋0⦌) f₂ = e₂ :=
      (SSet.yonedaEquiv_comp (pullback.lift (SSet.const e₂) (𝟙 (Δ[0] : SSet.{v})) _)
        (pullback.fst (Over.mk q).hom (SSet.const y))).symm.trans
        (by rw [pullback.lift_fst, SSet.yonedaEquiv_const])
    rw [mapπ₀_mk, mapπ₀_mk, hf₁, hf₂] at hMapEq
    exact hMapEq
  have hFiberLift : ∀ (y : B _⦋0⦌), ∃ e : E _⦋0⦌, q.app (op ⦋0⦌) e = y := by
    intro y
    obtain ⟨w⟩ := (hFib (SSet.const y)).1
    refine ⟨(pullback.fst (Over.mk q).hom (SSet.const y)).app (op ⦋0⦌) w, ?_⟩
    have hCond := ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := (Over.mk q).hom) (g := SSet.const y)) (op ⦋0⦌)) w
    exact hCond.trans (const_app_zero y _)
  constructor
  · intro c₁ c₂ hEq
    obtain ⟨e₁, rfl⟩ := π₀.mk_surjective c₁
    obtain ⟨e₂, rfl⟩ := π₀.mk_surjective c₂
    have hRel : Relation.EqvGen B.π₀Rel (q.app (op ⦋0⦌) e₁) (q.app (op ⦋0⦌) e₂) :=
      (π₀.mk_eq_mk_iff _ _).1 (by simpa only [mapπ₀_mk] using hEq)
    have hInd : ∀ y₁ y₂, Relation.EqvGen B.π₀Rel y₁ y₂ →
        ∀ u₁ u₂ : E _⦋0⦌, q.app (op ⦋0⦌) u₁ = y₁ → q.app (op ⦋0⦌) u₂ = y₂ →
        π₀.mk u₁ = π₀.mk u₂ := by
      intro y₁ y₂ hR
      induction hR with
      | rel a b hab =>
        intro u₁ u₂ h1 h2
        obtain ⟨γ⟩ := hab
        have hHorn : SSet.anodyneExtensions (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) := by
          rw [stdSimplex.δ_one_eq_const]
          exact leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyneExtensions_initialVertex_stdSimplex 1)
        let : HasLiftingProperty (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{v}) ⟶ Δ[1]) q :=
          hHorn _ ((fibration_iff q).1 inferInstance)
        have sq : CommSq (SSet.const u₁) (stdSimplex.δ (1 : Fin 2)) q (SSet.yonedaEquiv.symm γ.edge) :=
          ⟨by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
              Equiv.apply_symm_apply, γ.src_eq, h1]⟩
        let γTilde := sq.lift
        let u₁' : E _⦋0⦌ := E.δ 0 (SSet.yonedaEquiv γTilde)
        have hu₁ : E.δ 1 (SSet.yonedaEquiv γTilde) = u₁ := by
          rw [← stdSimplex.yonedaEquiv_δ_comp, sq.fac_left, SSet.yonedaEquiv_const]
        have hqu₁' : q.app (op ⦋0⦌) u₁' = b := by
          dsimp only [u₁']
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← SSet.yonedaEquiv_comp, Category.assoc, sq.fac_right,
            stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, γ.tgt_eq]
        exact (π₀.sound (Edge.mk (SSet.yonedaEquiv γTilde) hu₁ rfl)).trans
          (hSameFiber b u₁' u₂ hqu₁' h2)
      | refl a => exact fun u₁ u₂ h1 h2 ↦ hSameFiber a u₁ u₂ h1 h2
      | symm a b _ ih => exact fun u₁ u₂ h1 h2 ↦ (ih u₂ u₁ h2 h1).symm
      | trans a b c _ _ ih1 ih2 =>
        intro u₁ u₂ h1 h2
        obtain ⟨um, hum⟩ := hFiberLift b
        exact (ih1 u₁ um h1 hum).trans (ih2 um u₂ hum h2)
    exact hInd _ _ hRel e₁ e₂ rfl rfl
  · intro c
    obtain ⟨y, rfl⟩ := π₀.mk_surjective c
    obtain ⟨e, he⟩ := hFiberLift y
    exact ⟨π₀.mk e, by rw [mapπ₀_mk, he]⟩

/-- `SSet.uliftFunctor.{u + 1, u}` preserves `HasLiftingProperty (boundary n).ι`. -/
private theorem hasLiftingProperty_boundary_ulift {E B : SSet.{u}} (q : E ⟶ B) (n : ℕ)
    [HasLiftingProperty (boundary.{u} n).ι q] :
    HasLiftingProperty (boundary.{u + 1} n).ι ((SSet.uliftFunctor.{u + 1, u}).map q) := by
  constructor; intro f g sq
  let upS (k : SimplexCategoryᵒᵖ) (x : (Δ[n] : SSet.{u}).obj k) : (Δ[n] : SSet.{u + 1}).obj k :=
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)
  let dnS (k : SimplexCategoryᵒᵖ) (y : (Δ[n] : SSet.{u + 1}).obj k) : (Δ[n] : SSet.{u}).obj k :=
    stdSimplex.objEquiv.symm (stdSimplex.objEquiv y)
  have hUpDn (k) (y) : upS k (dnS k y) = y := by dsimp [upS, dnS]; simp
  have hDnUp (k) (x) : dnS k (upS k x) = x := by dsimp [upS, dnS]; simp
  let upB (k : SimplexCategoryᵒᵖ) (x : (boundary.{u} n : SSet.{u}).obj k) :
      (boundary.{u + 1} n : SSet.{u + 1}).obj k :=
    ⟨upS k x.1, (SSet.mem_boundary_iff_notMem_range _).2 (by
      obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range x.1).1 x.2
      exact ⟨r, fun ⟨j, hj⟩ ↦ hr ⟨j, hj⟩⟩)⟩
  let dnB (k : SimplexCategoryᵒᵖ) (y : (boundary.{u + 1} n : SSet.{u + 1}).obj k) :
      (boundary.{u} n : SSet.{u}).obj k :=
    ⟨dnS k y.1, (SSet.mem_boundary_iff_notMem_range _).2 (by
      obtain ⟨r, hr⟩ := (SSet.mem_boundary_iff_notMem_range y.1).1 y.2
      exact ⟨r, fun ⟨j, hj⟩ ↦ hr ⟨j, hj⟩⟩)⟩
  let f₀ : (boundary.{u} n : SSet.{u}) ⟶ E :=
    { app := fun k ↦ TypeCat.ofHom fun x ↦ (f.app k (upB k x)).down
      naturality := fun _ _ φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.down (ConcreteCategory.congr_hom (f.naturality φ) (upB _ x)) }
  let g₀ : (Δ[n] : SSet.{u}) ⟶ B :=
    { app := fun k ↦ TypeCat.ofHom fun x ↦ (g.app k (upS k x)).down
      naturality := fun _ _ φ ↦ by
        apply ConcreteCategory.hom_ext; intro x
        exact congrArg ULift.down (ConcreteCategory.congr_hom (g.naturality φ) (upS _ x)) }
  have sq₀ : CommSq f₀ (boundary.{u} n).ι q g₀ := ⟨by
    apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro x
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w k) (upB k x)
    exact congrArg ULift.down h⟩
  let l₀ := sq₀.lift
  let l : (Δ[n] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj E :=
    { app := fun k ↦ TypeCat.ofHom fun y ↦ ULift.up (l₀.app k (dnS k y))
      naturality := fun _ _ φ ↦ by
        apply ConcreteCategory.hom_ext; intro y
        exact congrArg ULift.up (ConcreteCategory.congr_hom (l₀.naturality φ) (dnS _ y)) }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq₀.fac_left k) (dnB k y)
    have hEq : upB k (dnB k y) = y := Subtype.ext (hUpDn k y.1)
    apply ULift.ext
    change l₀.app k (dnS k y.1) = (f.app k y).down
    rw [← hEq]
    exact h
  · apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro y
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app sq₀.fac_right k) (dnS k y)
    apply ULift.ext
    change q.app k (l₀.app k (dnS k y)) = (g.app k y).down
    rw [← hUpDn k y]
    exact h

/-- For any Kan fibration `p : Y ⟶ X`, `fibrewiseComponentsMap p` is a Kan fibration. -/
private theorem fibration_fibrewiseComponentsMap {Y X : SSet.{u}} (p : Y ⟶ X) [Fibration p] :
    Fibration (fibrewiseComponentsMap p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro U V j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨k⟩⟩ := hj
  constructor
  intro a b sq
  have hP : HasLiftingProperty (SSet.horn.{u} (n + 1) k).ι p :=
    (SSet.anodyneExtensions.horn_ι k) p ((fibration_iff p).1 inferInstance)
  have sqP : CommSq a (SSet.horn.{u} (n + 1) k).ι p (b ≫ fibrewiseComponentsProj p) :=
    ⟨calc a ≫ p
        = a ≫ fibrewiseComponentsMap p ≫ fibrewiseComponentsProj p :=
            congrArg (a ≫ ·) (fibrewiseComponentsMap_proj (p := p)).symm
      _ = (a ≫ fibrewiseComponentsMap p) ≫ fibrewiseComponentsProj p := (Category.assoc _ _ _).symm
      _ = (SSet.horn.{u} (n + 1) k).ι ≫ b ≫ fibrewiseComponentsProj p := by
            rw [sq.w, Category.assoc]⟩
  refine ⟨⟨sqP.lift, sqP.fac_left, ?_⟩⟩
  apply fibrewiseComponentsProj_horn_lift_unique
  · rw [sqP.fac_left_assoc, sq.w]
  · rw [Category.assoc, fibrewiseComponentsMap_proj, sqP.fac_right]

/-- Constant-section embedding `X' ⟶ sectionSpace (arrowFiberProj u') (𝟙 Δ[1])`. -/
private def constArrowFiberSectionMap {X' Y' : SSet.{v}} (u' : X' ⟶ Y') :
    (Δ[1] : SSet.{v}) ⊗ X' ⟶ arrowFiberModel u' where
  app m := TypeCat.ofHom fun p ↦
    ArrowFiberSimplex.mk p.1 (u'.app m p.2)
      (fun _ θ _ ↦ X'.map θ.op p.2)
      (fun φ θ _ ↦ by
        change X'.map (φ ≫ θ).op p.2 = X'.map φ.op (X'.map θ.op p.2)
        rw [op_comp, Functor.map_comp]; rfl)
      (fun _ θ _ ↦ by
        simpa only [NatTrans.comp_app, types_comp_apply] using
          ConcreteCategory.congr_hom (u'.naturality θ.op) p.2)
  naturality _ _ φ := by
    apply ConcreteCategory.hom_ext; intro p
    apply ArrowFiberSimplex.ext
    · rfl
    · exact ConcreteCategory.congr_hom (u'.naturality φ) p.2
    · intro k θ _ _
      change X'.map θ.op (X'.map φ p.2) = X'.map (θ ≫ φ.unop).op p.2
      rw [op_comp, Functor.map_comp]; rfl

private def constArrowFiberSection {X' Y' : SSet.{v}} (u' : X' ⟶ Y') :
    X' ⟶ sectionSpace (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{v})) :=
  (sectionSpaceHomEquiv (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{v})) X').symm
    ⟨constArrowFiberSectionMap u', by apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro p; rfl⟩

private theorem constArrowFiberSection_eval0 {X' Y' : SSet.{v}} (u' : X' ⟶ Y') :
    constArrowFiberSection u' ≫
      sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) ≫
      (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2))).hom ≫
      (arrowFiberZeroIso u').hom = 𝟙 X' := by
  have h1 : constArrowFiberSection u' ≫
      sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) ≫
      (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2))).hom ≫
      pullback.fst (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) =
      lift (stdSimplex.isTerminalObj₀.from X' ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 X') ≫
        constArrowFiberSectionMap u' := by
    rw [pointSectionSpaceIso_hom_fst, ← Category.assoc, ← Category.assoc]
    have hRes : constArrowFiberSection u' ≫
        sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) ≫
        pullback.fst ((ihom (Δ[0] : SSet.{v})).map (arrowFiberProj u')) _ =
        curry ((stdSimplex.δ (1 : Fin 2) ▷ X') ≫ constArrowFiberSectionMap u') := by
      rw [sectionSpaceRestrictTo_fst, ← Category.assoc]
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry]
      change (stdSimplex.δ (1 : Fin 2) ▷ X') ≫
        (sectionSpaceHomEquiv (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{v})) X' (constArrowFiberSection u')).val = _
      rw [constArrowFiberSection, Equiv.apply_symm_apply]
    rw [Category.assoc (constArrowFiberSection u'), hRes, comp_pointCotensorNatIso_hom,
      uncurry_curry, ← Category.assoc]
    congr 1
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z
  have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app h1 m) z
  let s : ArrowFiberSimplex u' m :=
    (pullback.fst (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2))).app m
      ((constArrowFiberSection u' ≫
        sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _) ≫
        (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2))).hom).app m z)
  change s.x m.unop (𝟙 m.unop) _ = z
  have hEqX : ∀ (a b : ArrowFiberSimplex u' m) (hab : a = b) (ha hb),
      a.x m.unop (𝟙 m.unop) ha = b.x m.unop (𝟙 m.unop) hb := by
    rintro a _ rfl ha hb; rfl
  rw [hEqX s _ hApp _ (fun j ↦ by
    change stdSimplex.asOrderHom ((stdSimplex.isTerminalObj₀.from X' ≫ stdSimplex.δ (1 : Fin 2)).app m z) j = 0
    exact δ_one_app_asOrderHom _ j)]
  change X'.map (𝟙 m) z = z
  rw [X'.map_id]; rfl

private theorem constArrowFiberSection_eval1 {X' Y' : SSet.{v}} (u' : X' ⟶ Y') :
    constArrowFiberSection u' ≫
      sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
      (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))).hom ≫
      (arrowFiberOneIso u').hom = u' := by
  have h1 : constArrowFiberSection u' ≫
      sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
      (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))).hom ≫
      pullback.fst (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) =
      lift (stdSimplex.isTerminalObj₀.from X' ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 X') ≫
        constArrowFiberSectionMap u' := by
    rw [pointSectionSpaceIso_hom_fst, ← Category.assoc, ← Category.assoc]
    have hRes : constArrowFiberSection u' ≫
        sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
        pullback.fst ((ihom (Δ[0] : SSet.{v})).map (arrowFiberProj u')) _ =
        curry ((stdSimplex.δ (0 : Fin 2) ▷ X') ≫ constArrowFiberSectionMap u') := by
      rw [sectionSpaceRestrictTo_fst, ← Category.assoc]
      apply uncurry_injective
      rw [uncurry_pre_app, uncurry_curry]
      change (stdSimplex.δ (0 : Fin 2) ▷ X') ≫
        (sectionSpaceHomEquiv (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{v})) X' (constArrowFiberSection u')).val = _
      rw [constArrowFiberSection, Equiv.apply_symm_apply]
    rw [Category.assoc (constArrowFiberSection u'), hRes, comp_pointCotensorNatIso_hom,
      uncurry_curry, ← Category.assoc]
    congr 1
  have h2 := congrArg (· ≫ arrowFiberProjY u') h1
  change constArrowFiberSection u' ≫
      sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
      (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))).hom ≫
      pullback.fst (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) ≫ arrowFiberProjY u' = u'
  calc constArrowFiberSection u' ≫
        sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
        (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))).hom ≫
        pullback.fst (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) ≫ arrowFiberProjY u'
      = (constArrowFiberSection u' ≫
        sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _) ≫
        (pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))).hom ≫
        pullback.fst (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2))) ≫ arrowFiberProjY u' := by
          simp only [Category.assoc]
    _ = (lift (stdSimplex.isTerminalObj₀.from X' ≫ stdSimplex.δ (0 : Fin 2)) (𝟙 X') ≫
          constArrowFiberSectionMap u') ≫ arrowFiberProjY u' := h2
    _ = u' := by
      apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro z; rfl

set_option maxHeartbeats 600000 in
/-- For a Kan fibration `r : E ⟶ X` in `KanCat.{u}`, the `0`-truncation edge `q_r` from
`exists_isLocalizationMorphism_kanFibrewiseComponents r` induces a bijection on `π₀` of every fibre. -/
theorem fiberπ₀Map_bijective_kanFibrewiseComponents {E X : KanCat.{u}} (r : E ⟶ X) [Fibration r.hom]
    (q_r : Edge (overcategoryVertex (spacesEdgeOfHom r))
                (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r))))
    (hq_r : (q_r.map (simplicialOvercategoryProjection _)).edge =
            (spacesEdgeOfHom (kanFibrewiseComponentsMap r)).edge)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    Function.Bijective (fiberπ₀Map q_r b) := by
  let : WeakEquivalence (kanFiberMap (edgeSectionSrcMap q_r) b) :=
    weakEquivalence_kanFiberMap_edgeSectionSrcMap q_r b
  have hSrcBij := bijective_mapπ₀_of_weakEquivalence (kanFiberMap (edgeSectionSrcMap q_r) b)
  suffices hTgtBij : Function.Bijective (mapπ₀ (kanFiberMap (edgeSectionTgtMap q_r) b)) by
    exact hTgtBij.comp (Equiv.ofBijective _ hSrcBij).symm.bijective
  -- Factor `edgeSectionTgtMap q_r` through `Λ[2, 1] ⟶ Δ[2]` (`isLeftAnodyne` inner horn!).
  let σ := edgeSimplexInSpaces q_r
  let u_edge : Edge (spaces.ofKan E) (spaces.ofKan (kanFibrewiseComponents r)) :=
    spacesEdgeOfHom (kanFibrewiseComponentsMap r)
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm u_edge.edge := by
    dsimp only [σ, edgeSimplexInSpaces]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, h2, ← simplicialOvercategoryProjection_homEquiv,
      SSet.yonedaEquiv_symm_comp, ← hq_r]
    rfl
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ σ =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X)
        (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r)))).edge :=
    δ_zero_edgeSimplexInSpaces q_r
  let ιH : (Λ[2, 1] : SSet.{u + 1}) ⟶ Δ[2] := (SSet.horn.{u + 1} 2 1).ι
  have hLA_horn : IsLeftAnodyne ιH := fun _ _ q hq ↦ hq 1 1 (by decide)
  let ι₀₁ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 1] := SSet.horn₂₁.ι₀₁
  let ι₁₂ : (Δ[1] : SSet.{u + 1}) ⟶ Λ[2, 1] := SSet.horn₂₁.ι₁₂
  have hι₀₁ : ι₀₁ ≫ ιH = stdSimplex.δ (2 : Fin 3) := by simp [ι₀₁, ιH]
  have hι₁₂ : ι₁₂ ≫ ιH = stdSimplex.δ (0 : Fin 3) := by simp [ι₁₂, ιH]
  have hHBase : (stdSimplex.δ (0 : Fin 2) ≫ ι₁₂) ≫ (ιH ≫ σ) = SSet.const (spaces.ofKan X) := by
    rw [Category.assoc, ← Category.assoc ι₁₂, hι₁₂, hδ₀,
      (overVertexEdgeStruct _ _).δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let HornOver : Over (spacesBaseSections (spaces.ofKan X)) :=
    Over.mk (sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 2) ≫ ι₁₂) hHBase)
  have hFibHorn : Fibration HornOver.hom := by
    have : Mono (stdSimplex.δ (0 : Fin 2) ≫ ι₁₂) :=
      SplitMono.mono ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    exact fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ hHBase
  let toHorn : edgeSectionOver q_r ⟶ HornOver :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} ιH rfl) (by
      dsimp only [edgeSectionOver, HornOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq]; congr 1
      rw [Category.assoc, hι₁₂]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl)
  let hornToTgt : HornOver ⟶ pointSliceFiberOver (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r))) :=
    Over.homMk (sectionSpaceRestrictTo spacesProj.{u} ι₁₂ (by rw [← Category.assoc, hι₁₂, hδ₀])) (by
      dsimp only [HornOver, pointSliceFiberOver, Over.mk_hom]
      rw [sectionSpaceRestrictTo_comp_eq])
  have hFacEdge : toHorn ≫ hornToTgt = edgeSectionTgtMap q_r := by
    apply Over.OverMorphism.ext
    simp only [toHorn, hornToTgt, edgeSectionTgtMap, Over.comp_left, Over.homMk_left]
    rw [sectionSpaceRestrictTo_comp_eq]; congr 1
  have hWeToHorn : WeakEquivalence toHorn.left :=
    weakEquivalence_sectionSpaceRestrictTo_leftAnodyne hLA_horn spacesProj.{u}
      (leftFibrations_fixedSourceArrowsTarget _) rfl
  let : Fibration HornOver.hom := hFibHorn
  let : WeakEquivalence toHorn.left := hWeToHorn
  have hWeFibToHorn : WeakEquivalence (kanFiberMap toHorn b) :=
    weakEquivalence_kanFiberMap toHorn b
  have hCompFib : kanFiberMap toHorn b ≫ kanFiberMap hornToTgt b = kanFiberMap (edgeSectionTgtMap q_r) b := by
    change ((Over.pullback b).map toHorn ≫ (Over.pullback b).map hornToTgt).left = _
    rw [← CategoryTheory.Functor.map_comp, hFacEdge]
  rw [← hCompFib]
  have hMapComp : mapπ₀ (kanFiberMap toHorn b ≫ kanFiberMap hornToTgt b) =
      mapπ₀ (kanFiberMap hornToTgt b) ∘ mapπ₀ (kanFiberMap toHorn b) :=
    funext (HigherToposTheory.RelativeHomotopyBoundary.mapπ₀_comp_apply _ _)
  rw [hMapComp]
  apply Function.Bijective.comp _ (bijective_mapπ₀_of_weakEquivalence (kanFiberMap toHorn b))
  -- `hornToTgt.left` is a pullback of `eval₁` along `SSet.horn₂₁.isPushout`.
  have hPbHorn := isPullback_sectionSpaceRestrictTo_of_isPushout SSet.horn₂₁.isPushout spacesProj.{u}
    (g := ιH ≫ σ)
    (gT := SSet.yonedaEquiv.symm u_edge.edge)
    (gB := SSet.yonedaEquiv.symm (overVertexEdgeStruct (spaces.ofKan X)
      (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r)))).edge)
    (gA := SSet.const (spaces.ofKan (kanFibrewiseComponents r)))
    (by rw [← Category.assoc, hι₀₁, hδ₂])
    (by rw [← Category.assoc, hι₁₂, hδ₀])
    (by rw [u_edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
    (by rw [(overVertexEdgeStruct _ _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
        simplicialOvercategoryProjection_overcategoryVertex])
  let eval₁ : sectionSpace spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge) ⟶
      spacesBaseSections (spaces.ofKan (kanFibrewiseComponents r)) :=
    sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 2))
      (by rw [u_edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero])
  have hFibEval₁ : Fibration eval₁ :=
    fibration_sectionSpaceRestrictTo_left (leftFibrations_fixedSourceArrowsTarget _) _ _
  -- Compare `eval₁` directly with `q_sec : sectionSpace (arrowFiberProj u') (𝟙 Δ[1]) ⟶ sectionSpace (arrowFiberProj u') (δ 0)`!
  obtain ⟨Eu⟩ := exists_arrowFiber_sectionEquivalence u_edge
  let u' := (SSet.uliftFunctor.{u + 1, u}).map (spacesHom u_edge).hom
  have hu'_eq : u' = (SSet.uliftFunctor.{u + 1, u}).map (fibrewiseComponentsMap r.hom) := by
    dsimp only [u', u_edge]
    have hEq := congrArg (fun f : E ⟶ kanFibrewiseComponents r ↦ f.hom)
      (spacesHom_spacesEdgeOfHom (kanFibrewiseComponentsMap r))
    rw [hEq]; rfl
  let : E.obj.KanComplex := E.property
  let : X.obj.KanComplex := X.property
  let : (kanFibrewiseComponents r).obj.KanComplex := (kanFibrewiseComponents r).property
  let : Fibration (fibrewiseComponentsMap r.hom) := fibration_fibrewiseComponentsMap r.hom
  have hFibU' : Fibration u' := by
    rw [hu'_eq]; exact fibration_uliftMap (fibrewiseComponentsMap r.hom)
  have hL0U' : HasLiftingProperty (boundary.{u + 1} 0).ι u' := by
    rw [hu'_eq]; exact hasLiftingProperty_boundary_ulift (fibrewiseComponentsMap r.hom) 0
  have hL1U' : HasLiftingProperty (boundary.{u + 1} 1).ι u' := by
    rw [hu'_eq]; exact hasLiftingProperty_boundary_ulift (fibrewiseComponentsMap r.hom) 1
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan E)).obj).KanComplex := by
    have : (spaces.vertexEquiv (spaces.ofKan E)).obj.KanComplex := (spaces.vertexEquiv _).property
    infer_instance
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan (kanFibrewiseComponents r))).obj).KanComplex := by
    have : (spaces.vertexEquiv (spaces.ofKan (kanFibrewiseComponents r))).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    infer_instance
  let π_u := pullback.snd spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge)
  have hTgtSrc : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u_edge.edge =
      SSet.const (spaces.ofKan (kanFibrewiseComponents r)) := by
    rw [u_edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let q_sec : sectionSpace (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{u + 1})) ⟶
      sectionSpace (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) :=
    sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _)
  let iso₁ : sectionSpace (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan (kanFibrewiseComponents r))).obj :=
    pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (0 : Fin 2)) ≪≫ arrowFiberOneIso u'
  have hFibQSec : Fibration (q_sec ≫ iso₁.hom) := by
    let : Fibration q_sec :=
      fibration_sectionSpaceRestrictTo_left (leftFibrations_arrowFiberProj u') _ _
    let : Fibration iso₁.hom := (fibration_iff _).2 ((fibrations _).of_isIso _)
    exact inferInstance
  have hWeConstSec : WeakEquivalence (constArrowFiberSection u') := by
    let q_sec0 := sectionSpaceRestrictTo (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) (Category.comp_id _)
    let iso₀ := pointSectionSpaceIso (arrowFiberProj u') (stdSimplex.δ (1 : Fin 2)) ≪≫ arrowFiberZeroIso u'
    have hLA : IsLeftAnodyne (stdSimplex.δ (1 : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
      rw [stdSimplex.δ_one_eq_const]
      exact (isLeftAnodyne_iff_leftAnodyneExtensions _).2 (leftAnodyneExtensions_initialVertex_stdSimplex 1)
    have hW0 : WeakEquivalence q_sec0 :=
      weakEquivalence_sectionSpaceRestrictTo_leftAnodyne hLA (arrowFiberProj u')
        (leftFibrations_arrowFiberProj u') (Category.comp_id _)
    have hW0' : WeakEquivalence (q_sec0 ≫ iso₀.hom) :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).comp_mem _ _
        ((weakEquivalence_iff _).1 hW0) ((weakEquivalences SSet.{u + 1}).of_isIso _))
    have hFac : constArrowFiberSection u' ≫ (q_sec0 ≫ iso₀.hom) = 𝟙 _ := by
      simpa only [q_sec0, iso₀, Iso.trans_hom, Category.assoc] using constArrowFiberSection_eval0 u'
    exact (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_postcomp _ _
      ((weakEquivalence_iff _).1 hW0') (hFac ▸ (weakEquivalences SSet.{u + 1}).id_mem _))
  have hConstSec_over : constArrowFiberSection u' ≫ (q_sec ≫ iso₁.hom) = u' := by
    simpa only [q_sec, iso₁, Iso.trans_hom, Category.assoc] using constArrowFiberSection_eval1 u'
  have hFibQSecConn : ∀ z : (Δ[0] : SSet.{u + 1}) ⟶ _,
      Nonempty ((kanFiber (Over.mk (q_sec ≫ iso₁.hom)) z) _⦋0⦌) ∧
        Subsingleton (π₀ (kanFiber (Over.mk (q_sec ≫ iso₁.hom)) z)) := by
    intro z
    let φ : Over.mk u' ⟶ Over.mk (q_sec ≫ iso₁.hom) :=
      Over.homMk (constArrowFiberSection u') hConstSec_over
    let : Fibration (Over.mk u').hom := hFibU'
    let : Fibration (Over.mk (q_sec ≫ iso₁.hom)).hom := hFibQSec
    let : WeakEquivalence φ.left := hWeConstSec
    let : HasLiftingProperty (boundary.{u + 1} 0).ι u' := hL0U'
    let : HasLiftingProperty (boundary.{u + 1} 1).ι u' := hL1U'
    have hWeF : WeakEquivalence (kanFiberMap φ z) := weakEquivalence_kanFiberMap φ z
    have hBij := bijective_mapπ₀_of_weakEquivalence (kanFiberMap φ z)
    obtain ⟨⟨w0⟩, hSub0⟩ := connected_fibers_of_hasLiftingProperty_boundary_zero_one u' z
    exact ⟨⟨(kanFiberMap φ z).app (op ⦋0⦌) w0⟩,
      ⟨fun a b' ↦ by
        obtain ⟨a₀, rfl⟩ := hBij.2 a
        obtain ⟨b₀, rfl⟩ := hBij.2 b'
        exact congrArg _ (Subsingleton.elim a₀ b₀)⟩⟩
  let fTot : sectionSpace spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge) ⟶
      sectionSpace (arrowFiberProj u') (𝟙 (Δ[1] : SSet.{u + 1})) :=
    (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge) (𝟙 (Δ[1] : SSet.{u + 1}))).inv ≫
    sectionSpacePostcompose π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w (𝟙 (Δ[1] : SSet.{u + 1}))
  let gBase : spacesBaseSections (spaces.ofKan (kanFibrewiseComponents r)) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv (spaces.ofKan (kanFibrewiseComponents r))).obj :=
    (eqToIso (congrArg (sectionSpace spacesProj.{u}) hTgtSrc.symm)).hom ≫
    (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge) (stdSimplex.δ (0 : Fin 2))).inv ≫
    sectionSpacePostcompose π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w (stdSimplex.δ (0 : Fin 2)) ≫
    iso₁.hom
  have hWeFTot : WeakEquivalence fTot := by
    have h1 : WeakEquivalence (sectionSpacePullbackIso spacesProj.{u}
        (SSet.yonedaEquiv.symm u_edge.edge) (𝟙 (Δ[1] : SSet.{u + 1}))).inv :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
    have h2 : WeakEquivalence (sectionSpacePostcompose π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w
        (𝟙 (Δ[1] : SSet.{u + 1}))) :=
      weakEquivalence_of_hasSimplicialHomotopyInverse _
        (Eu.isSecEquiv (Over.mk (𝟙 (Δ[1] : SSet.{u + 1})))).2.2
    dsimp only [fTot]; exact inferInstance
  have hWeGBase : WeakEquivalence gBase := by
    have h1 : WeakEquivalence (eqToIso (congrArg (sectionSpace spacesProj.{u}) hTgtSrc.symm)).hom :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
    have h2 : WeakEquivalence (sectionSpacePullbackIso spacesProj.{u}
        (SSet.yonedaEquiv.symm u_edge.edge) (stdSimplex.δ (0 : Fin 2))).inv :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
    have h3 : WeakEquivalence (sectionSpacePostcompose π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w
        (stdSimplex.δ (0 : Fin 2))) :=
      weakEquivalence_of_hasSimplicialHomotopyInverse _
        (Eu.isSecEquiv (Over.mk (stdSimplex.δ (0 : Fin 2)))).2.2
    have h4 : WeakEquivalence iso₁.hom :=
      (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
    dsimp only [gBase]; exact inferInstance
  have hFTot_over : fTot ≫ (q_sec ≫ iso₁.hom) = eval₁ ≫ gBase := by
    dsimp only [fTot, gBase, q_sec]
    rw [Category.assoc, ← Category.assoc (sectionSpacePostcompose _ _ _ _ _),
      ← sectionSpacePostcompose_restrictTo π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w
        (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _),
      ← Category.assoc (sectionSpacePullbackIso _ _ _).inv,
      ← Category.assoc (sectionSpacePullbackIso _ _ _).inv,
      ← sectionSpaceRestrictTo_pullbackIso_inv spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge)
        (stdSimplex.δ (0 : Fin 2)) (Category.comp_id _)]
    simp only [Category.assoc]
    have hCast : ∀ {g₁ g₂ : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}} (hg : g₁ = g₂)
        (hk : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm u_edge.edge = g₁),
        sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 2)) (hk.trans hg) ≫
          (eqToIso (congrArg (sectionSpace spacesProj.{u}) hg.symm)).hom =
        sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (0 : Fin 2)) hk := by
      rintro g₁ _ rfl hk; simp
    have hStep := hCast hTgtSrc (by simp)
    simpa only [eval₁, Category.assoc] using congrArg
      (· ≫ (sectionSpacePullbackIso spacesProj.{u} (SSet.yonedaEquiv.symm u_edge.edge)
        (stdSimplex.δ (0 : Fin 2))).inv ≫
        sectionSpacePostcompose π_u (arrowFiberProj u') Eu.hom.left Eu.hom.w (stdSimplex.δ (0 : Fin 2)) ≫
        iso₁.hom) hStep.symm
  -- Hence every strict fiber of `eval₁` is weakly equivalent to a fiber of `q_sec ≫ iso₁.hom`, hence nonempty & path-connected!
  have hFibEval₁Conn : ∀ y : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan (kanFibrewiseComponents r)),
      Nonempty ((kanFiber (Over.mk eval₁) y) _⦋0⦌) ∧ Subsingleton (π₀ (kanFiber (Over.mk eval₁) y)) := by
    intro y
    let : Fibration eval₁ := hFibEval₁
    let : Fibration (q_sec ≫ iso₁.hom) := hFibQSec
    let : WeakEquivalence fTot := hWeFTot
    let : WeakEquivalence gBase := hWeGBase
    let fibMap : kanFiber (Over.mk eval₁) y ⟶ kanFiber (Over.mk (q_sec ≫ iso₁.hom)) (y ≫ gBase) :=
      pullback.lift (pullback.fst eval₁ y ≫ fTot) (pullback.snd eval₁ y) (by
        dsimp only [Over.mk_hom]
        rw [Category.assoc, hFTot_over, ← Category.assoc, pullback.condition, Category.assoc])
    let : WeakEquivalence fibMap :=
      weakEquivalence_fiberComparison_over_base fTot gBase hFTot_over y
    have hBij := bijective_mapπ₀_of_weakEquivalence fibMap
    obtain ⟨⟨w1⟩, hSub1⟩ := hFibQSecConn (y ≫ gBase)
    obtain ⟨c0, hc0⟩ := hBij.2 (π₀.mk w1)
    obtain ⟨w0, rfl⟩ := π₀.mk_surjective c0
    exact ⟨⟨w0⟩, ⟨fun a b' ↦ hBij.1 (hSub1.elim _ _)⟩⟩
  -- Since `kanFiberMap hornToTgt b` is a pullback of `eval₁` along `pullback.fst _ b ≫ eval₀`,
  -- its strict fibers are isomorphic to strict fibers of `eval₁`, hence nonempty & path-connected!
  let W₂ := overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r))
  have hPbFib : IsPullback
      (kanFiberMap hornToTgt b)
      (pullback.fst HornOver.hom b ≫
        sectionSpaceRestrictTo spacesProj.{u} ι₀₁ (by rw [← Category.assoc, hι₀₁, hδ₂]))
      (pullback.fst (pointSliceFiberOver W₂).hom b ≫
        sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) (by
          rw [(overVertexEdgeStruct _ _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
            simplicialOvercategoryProjection_overcategoryVertex]))
      eval₁ := by
    have hLeftPb : IsPullback (kanFiberMap hornToTgt b) (pullback.fst HornOver.hom b)
        (pullback.fst (pointSliceFiberOver W₂).hom b) hornToTgt.left := by
      have hOuter : IsPullback (pullback.fst HornOver.hom b) (pullback.snd HornOver.hom b)
          (hornToTgt.left ≫ (pointSliceFiberOver W₂).hom) b := by
        rw [Over.w hornToTgt]; exact IsPullback.of_hasPullback HornOver.hom b
      have hOuter' : IsPullback (kanFiberMap hornToTgt b ≫ pullback.snd (pointSliceFiberOver W₂).hom b)
          (pullback.fst HornOver.hom b) b (hornToTgt.left ≫ (pointSliceFiberOver W₂).hom) := by
        rw [kanFiberMap_snd]; exact hOuter.flip
      exact IsPullback.of_right hOuter' (kanFiberMap_fst hornToTgt b)
        (IsPullback.of_hasPullback (pointSliceFiberOver W₂).hom b).flip
    exact (hLeftPb.flip.paste_horiz hPbHorn).flip
  have hFibKT : Fibration (kanFiberMap hornToTgt b) :=
    (fibration_iff _).2 ((fibrations _).of_isPullback hPbFib.flip (mem_fibrations _))
  let : Fibration (kanFiberMap hornToTgt b) := hFibKT
  let : (kanFiber HornOver b).KanComplex := kanFiber_kanComplex_of_fibration HornOver b
  apply bijective_mapπ₀_of_fibration_connected_fibers (kanFiberMap hornToTgt b)
  intro y
  have hIso : kanFiber (Over.mk (kanFiberMap hornToTgt b)) y ≅
      kanFiber (Over.mk eval₁) (y ≫ pullback.fst (pointSliceFiberOver W₂).hom b ≫
        sectionSpaceRestrictTo spacesProj.{u} (stdSimplex.δ (1 : Fin 2)) (by
          rw [(overVertexEdgeStruct _ _).δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
            simplicialOvercategoryProjection_overcategoryVertex])) :=
    ((IsPullback.of_hasPullback (Over.mk (kanFiberMap hornToTgt b)).hom y).paste_horiz
      hPbFib.flip).isoPullback
  obtain ⟨⟨w0⟩, hSub0⟩ := hFibEval₁Conn _
  refine ⟨⟨hIso.inv.app (op ⦋0⦌) w0⟩, ⟨fun a b' ↦ ?_⟩⟩
  let : WeakEquivalence hIso.hom :=
    (weakEquivalence_iff _).2 ((weakEquivalences SSet.{u + 1}).of_isIso _)
  have hInj : Function.Injective (mapπ₀ hIso.hom) :=
    (bijective_mapπ₀_of_weakEquivalence hIso.hom).1
  exact hInj (hSub0.elim _ _)

set_option maxHeartbeats 600000 in
/-- **Fibrewise `π₀` invariance of `0`-truncations in `pointSlice spaces.{u} (spaces.ofKan X)`**:
every `0`-truncation edge `m : Edge W₁ W₂` in `pointSlice spaces.{u} (spaces.ofKan X)` induces a
bijection `fiberπ₀Map m b : π₀ (pointSliceFiber W₁ b) → π₀ (pointSliceFiber W₂ b)`. -/
theorem fiberπ₀Map_bijective_of_isLocalizationMorphism_zero {X : KanCat.{u}}
    {W₁ W₂ : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
    (m : Edge W₁ W₂)
    (hm : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm m.edge))
    (b : (Δ[0] : SSet.{u + 1}) ⟶ spacesBaseSections (spaces.ofKan X)) :
    Function.Bijective (fiberπ₀Map m b) := by
  let : (simplicialOvercategory (SSet.const (spaces.ofKan X) :
      (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let U : KanCat.{u} := spaces.vertexEquiv
    ((simplicialOvercategoryProjection (SSet.const (spaces.ofKan X))).app (op ⦋0⦌) W₁)
  have hU : spaces.ofKan U =
      (simplicialOvercategoryProjection (SSet.const (spaces.ofKan X))).app (op ⦋0⦌) W₁ :=
    spaces.ofKan_vertexEquiv _
  let eW₁ : Edge (spaces.ofKan U) (spaces.ofKan X) :=
    (overVertexEdgeStruct (spaces.ofKan X) W₁).ofEq hU.symm rfl
  let g : U ⟶ X := spacesHom eW₁
  -- Factor `g.hom : U.obj ⟶ X.obj` in `kanQuillenModelCategory` as `TrivialCofibration i ≫ Fibration r`.
  let : ModelCategory SSet.{u} := kanQuillenModelCategory
  let fac := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) g.hom
  obtain ⟨_, hw_i⟩ := (mem_trivialCofibrations_iff fac.i).1 fac.hi
  let hr_fib : Fibration fac.p := (fibration_iff _).2 fac.hp
  let : X.obj.KanComplex := X.property
  let : fac.Z.KanComplex := isFibrant_of_fibration fac.p
  let E : KanCat.{u} := KanCat.of fac.Z
  let i : U ⟶ E := ObjectProperty.homMk fac.i
  let r : E ⟶ X := ObjectProperty.homMk fac.p
  let : Fibration r.hom := hr_fib
  have hir : i ≫ r = g := by ext1; exact fac.fac
  have hIsoI : IsIso (homMk (spacesEdgeOfHom i)) := by
    let : U.obj.KanComplex := U.property
    let : E.obj.KanComplex := E.property
    have hEqEdge : spacesEdge fac.i = spacesEdgeOfHom i := spacesEdge_eq_spacesEdgeOfHom fac.i
    rw [← hEqEdge]
    exact isIso_homMk_spacesEdge fac.i ((weakEquivalence_iff fac.i).1 hw_i)
  -- Lift `i ≫ r = g` to an isomorphism `e_fac : W₁ ⟶ overcategoryVertex (spacesEdgeOfHom r)` in `pointSlice`.
  have hEdgeG : homMk (spacesEdgeOfHom g) = homMk eW₁ := by
    have hEq := spacesEdge_spacesHom eW₁
    exact congrArg homMk (Edge.ext (by
      change (spacesEdgeOfHom (ObjectProperty.homMk (spacesHom eW₁).hom : U ⟶ X)).edge = eW₁.edge
      rw [← spacesEdge_eq_spacesEdgeOfHom (spacesHom eW₁).hom, hEq]))
  have c_ir := spacesCompStruct i r
  rw [hir] at c_ir
  obtain ⟨e_g_r, he_g_r⟩ := exists_edge_overcategoryVertex_of_compStruct c_ir
  have hIso_gr : IsIso (homMk e_g_r) :=
    isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) e_g_r
      (isIso_homMk_of_edge_eq (spacesEdgeOfHom i) _ he_g_r.symm hIsoI)
  -- Compare `W₁` with `overcategoryVertex (spacesEdgeOfHom g)`.
  have hIso_W₁_g : Nonempty (HomotopyCategory.mk W₁ ≅
      HomotopyCategory.mk (overcategoryVertex (spacesEdgeOfHom g))) := by
    have hProjW₁ : overcategoryVertex (overVertexEdgeStruct (spaces.ofKan X) W₁) = W₁ :=
      overcategoryVertex_overVertexEdgeStruct (spaces.ofKan X) W₁
    have hEqEdge : homMk (spacesEdgeOfHom g) =
        eqToHom (congrArg HomotopyCategory.mk hU) ≫
        homMk (overVertexEdgeStruct (spaces.ofKan X) W₁) := by
      have key : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b) (p : Edge b (spaces.ofKan X)),
          homMk (p.ofEq hab.symm rfl) = eqToHom (congrArg HomotopyCategory.mk hab) ≫ homMk p := by
        rintro a _ rfl p; rw [eqToHom_refl, Category.id_comp]; rfl
      rw [hEdgeG, key hU]
    -- Build an equivalence edge in `pointSlice` over `Edge.id (spaces.ofKan U)`!
    let e_id : Edge (spaces.ofKan U) ((simplicialOvercategoryProjection _).app (op ⦋0⦌) W₁) :=
      (Edge.id (spaces.ofKan U)).ofEq rfl hU
    obtain ⟨σ⟩ := compStruct_of_homMk_comp_eq (by
      have : homMk e_id = eqToHom (congrArg HomotopyCategory.mk hU) := by
        have key : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b),
            homMk ((Edge.id a).ofEq rfl hab) = eqToHom (congrArg HomotopyCategory.mk hab) := by
          rintro a _ rfl; exact HomotopyCategory.homMk_id a
        exact key hU
      rw [this, ← hEqEdge] : homMk e_id ≫ homMk (overVertexEdgeStruct (spaces.ofKan X) W₁) =
        homMk (spacesEdgeOfHom g))
    obtain ⟨e_W, he_W⟩ := exists_edge_overcategoryVertex_of_compStruct σ
    let e_W' : Edge (overcategoryVertex (spacesEdgeOfHom g)) W₁ := e_W.ofEq rfl hProjW₁
    have hIsoW : IsIso (homMk e_W') := by
      apply isIso_homMk_of_isRightFibration _ (isRightFibration_simplicialOvercategoryProjection _) e_W'
      have hIdIso : IsIso (homMk e_id) := by
        have key : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b),
            IsIso (homMk ((Edge.id a).ofEq rfl hab)) := by
          rintro a _ rfl; rw [show (Edge.id a).ofEq rfl rfl = Edge.id a from rfl,
            HomotopyCategory.homMk_id]; infer_instance
        exact key hU
      exact isIso_homMk_of_edge_eq e_id _ he_W.symm hIdIso
    exact ⟨(asIso (homMk e_W')).symm⟩
  obtain ⟨isoW₁_g⟩ := hIso_W₁_g
  let : IsIso (homMk e_g_r) := hIso_gr
  let isoW₁_r : HomotopyCategory.mk W₁ ≅ HomotopyCategory.mk (overcategoryVertex (spacesEdgeOfHom r)) :=
    isoW₁_g ≪≫ asIso (homMk e_g_r)
  -- Obtain the `0`-truncation `q_r` of `overcategoryVertex (spacesEdgeOfHom r)`.
  obtain ⟨q_r, hq_r_proj, hq_r_loc⟩ := exists_isLocalizationMorphism_kanFibrewiseComponents r
  -- By uniqueness of `0`-truncation, `homMk m` and `homMk q_r` are isomorphic in the arrow category!
  have hBijM := ((isLocalizationMorphism_zero_iff_bijective m).1 hm)
  have hBijQ := ((isLocalizationMorphism_zero_iff_bijective q_r).1 hq_r_loc)
  obtain ⟨ψ, hψ⟩ := (hBijM.2 _ hBijQ.1).2 (isoW₁_r.hom ≫ homMk q_r)
  obtain ⟨ψInv, hψInv⟩ := (hBijQ.2 _ hBijM.1).2 (isoW₁_r.inv ≫ homMk m)
  have hIsoψ : IsIso ψ := by
    refine ⟨ψInv, ?_, ?_⟩
    · apply (hBijM.2 _ hBijM.1).1
      dsimp only
      rw [← Category.assoc, show homMk m ≫ ψ = isoW₁_r.hom ≫ homMk q_r from hψ,
        Category.assoc, show homMk q_r ≫ ψInv = isoW₁_r.inv ≫ homMk m from hψInv,
        Iso.hom_inv_id_assoc, Category.comp_id]
    · apply (hBijQ.2 _ hBijQ.1).1
      dsimp only
      rw [← Category.assoc, show homMk q_r ≫ ψInv = isoW₁_r.inv ≫ homMk m from hψInv,
        Category.assoc, show homMk m ≫ ψ = isoW₁_r.hom ≫ homMk q_r from hψ,
        Iso.inv_hom_id_assoc, Category.comp_id]
  obtain ⟨e₁Raw, he₁⟩ := exists_edge_of_homotopyCategory_hom isoW₁_r.hom
  let e₁ : Edge W₁ (overcategoryVertex (spacesEdgeOfHom r)) := e₁Raw
  obtain ⟨e₂Raw, he₂⟩ := exists_edge_of_homotopyCategory_hom ψ
  let e₂ : Edge W₂ (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r))) := e₂Raw
  obtain ⟨dRaw, hd⟩ := exists_edge_of_homotopyCategory_hom (homMk m ≫ ψ)
  let d : Edge W₁ (overcategoryVertex (spacesEdgeOfHom (kanFibrewiseComponentsProj r))) := dRaw
  obtain ⟨σ₁⟩ := compStruct_of_homMk_comp_eq (by rw [he₂, hd] : homMk m ≫ homMk e₂ = homMk d)
  obtain ⟨σ₂⟩ := compStruct_of_homMk_comp_eq (by rw [he₁, ← hψ, hd] : homMk e₁ ≫ homMk q_r = homMk d)
  have hComm : fiberπ₀Map e₂ b ∘ fiberπ₀Map m b = fiberπ₀Map q_r b ∘ fiberπ₀Map e₁ b := by
    rw [← fiberπ₀Map_comp σ₁ b, ← fiberπ₀Map_comp σ₂ b]
  have hBijE₁ : Function.Bijective (fiberπ₀Map e₁ b) :=
    fiberπ₀Map_bijective_of_isIso e₁ (by rw [he₁]; infer_instance) b
  have hBijE₂ : Function.Bijective (fiberπ₀Map e₂ b) :=
    fiberπ₀Map_bijective_of_isIso e₂ (by rw [he₂]; exact hIsoψ) b
  have hBijQ_fib : Function.Bijective (fiberπ₀Map q_r b) :=
    fiberπ₀Map_bijective_kanFibrewiseComponents r q_r hq_r_proj b
  have hCompBij : Function.Bijective (fiberπ₀Map e₂ b ∘ fiberπ₀Map m b) := by
    rw [hComm]; exact hBijQ_fib.comp hBijE₁
  exact ⟨Function.Injective.of_comp hCompBij.1, fun y ↦ by
    obtain ⟨x, hx⟩ := hCompBij.2 (fiberπ₀Map e₂ b y)
    exact ⟨x, hBijE₂.1 hx⟩⟩

end ZeroTruncationFiberInvariance

end

end HigherToposTheory.RelativeHomotopySequence
