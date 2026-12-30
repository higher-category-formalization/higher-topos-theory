module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.LeftFibrationUniqueness
public import HigherToposTheory.Chapter6.SpacesUniverseEmbedding

import HigherToposTheory.Chapter2.LeftFibrationEquivalences
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import all HigherToposTheory.Chapter5.CovariantLimitRestriction
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter6.SpacesUniverseEmbedding

/-!
# Representability in ∞-topoi (HTT Proposition 5.5.2.2)

This module proves [HTT Proposition 5.5.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=481)
for presheaf ∞-categories `P(A)`, arbitrary localizations of presheaf ∞-categories, and in
particular every ∞-topos `X` (`IsInfinityTopos`), together with the large-space sheaf
specialization used in Steps 2–3 of HTT Lemma 6.3.5.25:

- `exists_representingObject_printedPresheaves`: every `u`-small-limit-preserving functor
  `F : (printedPresheaves A)ᵒᵖ ⟶ spaces.{u}` is represented by `f = jᵒᵖ ≫ F ∈ P(A)`.
- `exists_representingObject_of_localization`: every `u`-small-limit-preserving functor
  `F : Xᵒᵖ ⟶ spaces.{u}` on a localization `X` of `P(A)` is represented by an object `U ∈ X`.
- `exists_representingObject_of_isInfinityTopos`: HTT Proposition 5.5.2.2 for every
  `IsInfinityTopos.{u, u + 1} X`.
- `exists_representingObject_largeSpaceSheaf_of_essentiallySmall`: every large-space-valued sheaf
  `F ∈ LargeUniverseToposSheaves.largeSheaves.{u} X` on an ∞-topos `X` whose values are
  essentially `u`-small is represented by an object `U ∈ X`.

The draft Book PR #1696 proves HTT Proposition 5.5.2.2 for presentable quasicategories
(`PresentableRepresentability.representable_iff_preservesSmallLimits`). Once it lands, together
with the presentability of ∞-topoi, `exists_representingObject_of_isInfinityTopos` should become
its corollary.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

open LargeUniverseToposSheaves (PreservesSmallLimits preservesSmallLimits_comp)

noncomputable section

private abbrev U₀ := SSet.uliftFunctor.{u + 1, u}
private abbrev V := SSet.uliftFunctor.{u + 2, u + 1}

namespace ToposRepresentability

/-- Canonical isomorphism `(Xᵒᵖ)↑ ≅ (X↑)ᵒᵖ` commuting with `uliftFunctor` and `opFunctor`. -/
def uliftOpIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{v, u}).obj X.op ≅ ((SSet.uliftFunctor.{v, u}).obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

theorem uliftOpIso_naturality {X Y : SSet.{u}} (f : X ⟶ Y) :
    (SSet.uliftFunctor.{v, u}).map (SSet.opFunctor.map f) ≫ (uliftOpIso.{u, v} Y).hom =
      (uliftOpIso.{u, v} X).hom ≫ SSet.opFunctor.map ((SSet.uliftFunctor.{v, u}).map f) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl

end ToposRepresentability

private theorem isIso_homMk_of_same_edge_aux {B : SSet.{v}} [B.Quasicategory]
    {x₁ y₁ x₂ y₂ : B _⦋0⦌} {e₁ : B.Edge x₁ y₁} (e₂ : B.Edge x₂ y₂)
    (h : IsIso (SSet.HomotopyCategory.homMk e₁))
    (heq : e₁.edge = e₂.edge) :
    IsIso (SSet.HomotopyCategory.homMk e₂) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (B.δ 1) heq).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (B.δ 0) heq).trans e₂.tgt_eq)
  subst hx; subst hy
  have : e₁ = e₂ := SSet.Edge.ext heq
  subst this
  exact h

private theorem isIso_op_edge {B : SSet.{v}} [B.Quasicategory] {x y : B _⦋0⦌} (e : B.Edge x y)
    (he : IsIso (SSet.HomotopyCategory.homMk e)) :
    let hδ : ∀ {n : ℕ} (i : Fin (n + 2)) (s : B _⦋n + 1⦌),
        B.op.δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (B.δ i.rev s) := by
      intro n i s
      change SSet.opObjEquiv.symm (B.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op s) = _
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
        ext j; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
      rw [hrev]; rfl
    IsIso (SSet.HomotopyCategory.homMk
      (SSet.Edge.mk (SSet.opObjEquiv.symm e.edge)
        ((hδ (1 : Fin 2) e.edge).trans (congrArg SSet.opObjEquiv.symm e.tgt_eq))
        ((hδ (0 : Fin 2) e.edge).trans (congrArg SSet.opObjEquiv.symm e.src_eq)) :
        B.op.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x))) := by
  intro hδ
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  have hσ : ∀ (a : B _⦋0⦌),
      SSet.opObjEquiv.symm (SSet.Edge.id a).edge = (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge := by
    intro a
    change SSet.opObjEquiv.symm (B.map (SimplexCategory.σ (0 : Fin 1)).op a) =
      SSet.opObjEquiv.symm (B.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a)
    congr 1
    have : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 := by
      ext j; fin_cases j <;> rfl
    rw [this]
  let eOp : B.op.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
    SSet.Edge.mk (SSet.opObjEquiv.symm e.edge)
      ((hδ (1 : Fin 2) e.edge).trans (congrArg SSet.opObjEquiv.symm e.tgt_eq))
      ((hδ (0 : Fin 2) e.edge).trans (congrArg SSet.opObjEquiv.symm e.src_eq))
  let invOp : B.op.Edge (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y) :=
    SSet.Edge.mk (SSet.opObjEquiv.symm inv.inv.edge)
      ((hδ (1 : Fin 2) inv.inv.edge).trans (congrArg SSet.opObjEquiv.symm inv.inv.tgt_eq))
      ((hδ (0 : Fin 2) inv.inv.edge).trans (congrArg SSet.opObjEquiv.symm inv.inv.src_eq))
  refine (isIso_homMk_iff_nonempty_invStruct eOp).2 ⟨{
    inv := invOp
    homInvId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.invHomId.simplex)
      ((hδ (2 : Fin 3) _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₀))
      ((hδ (0 : Fin 3) _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₂))
      ((hδ (1 : Fin 3) _).trans ((congrArg SSet.opObjEquiv.symm inv.invHomId.d₁).trans (hσ y)))
    invHomId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.homInvId.simplex)
      ((hδ (2 : Fin 3) _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₀))
      ((hδ (0 : Fin 3) _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₂))
      ((hδ (1 : Fin 3) _).trans ((congrArg SSet.opObjEquiv.symm inv.homInvId.d₁).trans (hσ x))) }⟩

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_op {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) := by
  let : B.op.Quasicategory := quasicategory_op
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  let H' : A.op ⊗ Δ[1] ⟶ B.op :=
    (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
      (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv ≫
      SSet.opFunctor.map H
  have hH'₀ : SSet.ι₀ ≫ H' = SSet.opFunctor.map g := by
    have hpt : SSet.ι₀ ≫ (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
        (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
        SSet.opFunctor.map SSet.ι₁ := by
      rw [← Category.assoc, Iso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.ι₁, CartesianMonoidalCategory.prodComparison_fst,
          ← CategoryTheory.Functor.map_comp]
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, ← Category.assoc, show (SSet.ι₀ ≫ (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv)) ≫
      (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
      SSet.opFunctor.map SSet.ι₁ by rw [Category.assoc, hpt],
      ← SSet.opFunctor.map_comp, h₁]
  have hH'₁ : SSet.ι₁ ≫ H' = SSet.opFunctor.map f := by
    have hpt : SSet.ι₁ ≫ (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
        (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
        SSet.opFunctor.map SSet.ι₀ := by
      rw [← Category.assoc, Iso.comp_inv_eq]
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.ι₁, CartesianMonoidalCategory.prodComparison_fst,
          ← CategoryTheory.Functor.map_comp]
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
        apply stdSimplex.ext; intro j; rfl
    rw [← Category.assoc, ← Category.assoc, show (SSet.ι₁ ≫ (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv)) ≫
      (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
      SSet.opFunctor.map SSet.ι₀ by rw [Category.assoc, hpt],
      ← SSet.opFunctor.map_comp, h₀]
  have hEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H' := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro x
    let x₀ : A _⦋0⦌ := SSet.opObjEquiv x
    have hxH := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH x₀
    have hedge : cylinderEdge H' x =
        SSet.opObjEquiv.symm (cylinderEdge H x₀) := by
      unfold cylinderEdge
      have hcomm : IntervalCorrespondence.intervalEdge x ≫
          (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv) ≫
          (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
          (stdSimplex.opIso ⦋1⦌).inv ≫
          SSet.opFunctor.map (IntervalCorrespondence.intervalEdge x₀) := by
        rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc]
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      dsimp only [H']
      rw [← Category.assoc, ← Category.assoc, show (IntervalCorrespondence.intervalEdge x ≫
        (𝟙 A.op ⊗ₘ (stdSimplex.opIso ⦋1⦌).inv)) ≫
        (CartesianMonoidalCategory.prodComparisonIso SSet.opFunctor A Δ[1]).inv =
        (stdSimplex.opIso ⦋1⦌).inv ≫ SSet.opFunctor.map (IntervalCorrespondence.intervalEdge x₀) by
          rw [Category.assoc, hcomm],
        Category.assoc, ← SSet.opFunctor.map_comp, SSet.yonedaEquiv_comp]
      change SSet.opObjEquiv.symm ((IntervalCorrespondence.intervalEdge x₀ ≫ H).app (op ⦋1⦌)
        (SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv))) = _
      have hrev1 : SSet.opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
          SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{v})) := by
        apply stdSimplex.objEquiv.injective
        ext j; fin_cases j <;> rfl
      rw [hrev1, ← SSet.yonedaEquiv_comp, Category.id_comp]
    have hiso := isIso_op_edge (SSet.Edge.mk' (cylinderEdge H x₀)) hxH
    exact isIso_homMk_of_same_edge_aux (SSet.Edge.mk' (cylinderEdge H' x)) hiso hedge.symm
  exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (isoClass_of_equivalenceCylinder H' hH'₀ hH'₁ hEq)).symm

private theorem areHomotopic_iff_op {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B} :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) ↔ AreHomotopic f g := by
  refine ⟨fun h ↦ ?_, areHomotopic_op⟩
  let : B.op.Quasicategory := quasicategory_op
  have h2 := areHomotopic_op h
  let eA := SSet.opFunctorCompOpFunctorIso.app A
  let eB := SSet.opFunctorCompOpFunctorIso.app B
  have hnatf : (SSet.opFunctor ⋙ SSet.opFunctor).map f ≫ eB.hom = eA.hom ≫ f :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality f
  have hnatg : (SSet.opFunctor ⋙ SSet.opFunctor).map g ≫ eB.hom = eA.hom ≫ g :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality g
  have hf : eA.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f) ≫ eB.hom = f := by
    change eA.inv ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map f ≫ eB.hom = f
    rw [hnatf, Iso.inv_hom_id_assoc]
  have hg : eA.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map g) ≫ eB.hom = g := by
    change eA.inv ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map g ≫ eB.hom = g
    rw [hnatg, Iso.inv_hom_id_assoc]
  rw [← hf, ← hg]
  exact (h2.comp_right eB.hom).comp_left eA.inv

set_option backward.isDefEq.respectTransparency false in
private theorem admitsSmallColimits_op_spaces :
    PresheafAmbient.AdmitsSmallColimits.{u} spaces.{u + 1}.op := by
  let : spaces.{u + 1}.op.Quasicategory := quasicategory_op
  intro K hK d
  let : FunctorToTypes.Small.{u + 1} K.op := fun d' ↦ by
    let : Small.{u} (K.obj (op d'.unop)) := hK (op d'.unop)
    exact Small.mk' ((equivShrink.{u} (K.obj (op d'.unop))).trans Equiv.ulift.{u + 1, u}.symm)
  let d' : K.op ⟶ spaces.{u + 1} :=
    SSet.opFunctor.map d ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces d'
  let q' : simplicialRightCone K ⟶ spaces.{u + 1}.op :=
    (simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv) ≫
      oppositeLimitConeDiagram q
  have hcolim : IsColimitDiagram q' := by
    apply (isColimitDiagram_restrict_iff
      (isCofinal_of_isIso (SSet.opFunctorCompOpFunctorIso.app K).inv) _).1
    exact (isLimitDiagram_iff_isColimitDiagram_opposite q).1 hlim
  refine ⟨q', ?_, hcolim⟩
  have hrestrict : simplicialRightConeDiagram.app K.op.op ≫ oppositeLimitConeDiagram q =
      SSet.opFunctor.map (simplicialLeftConeDiagram.app K.op ≫ q) := by
    unfold oppositeLimitConeDiagram
    rw [← Category.assoc, simplicialLeftConeOpIso_inv_diagram, SSet.opFunctor.map_comp]
  dsimp only [q']
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  change (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
    simplicialRightConeDiagram.app K.op.op ≫ oppositeLimitConeDiagram q = d
  rw [hrestrict, hq]
  dsimp only [d']
  rw [SSet.opFunctor.map_comp, ← Category.assoc]
  change (SSet.opFunctorCompOpFunctorIso.inv.app K ≫ (SSet.opFunctor ⋙ SSet.opFunctor).map d) ≫
    SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom = d
  rw [← SSet.opFunctorCompOpFunctorIso.inv.naturality d, Category.assoc]
  have hid' : (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}.op).inv ≫
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom = 𝟙 _ := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro x; rfl
  change d ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}.op).inv ≫
    SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app spaces.{u + 1}).hom = d
  rw [hid']
  exact Category.comp_id d

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_op_of_preservesSmallLimits {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {G : B ⟶ C} (hG : PreservesSmallLimits.{u, v} G) :
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map G) := by
  intro K hK c hc
  let : FunctorToTypes.Small.{u} K.op := fun d' ↦ hK (op d'.unop)
  let : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ (𝟭 SSet.{v}).obj K) :=
    fun d' ↦ hK (op d'.unop)
  let : B.op.Quasicategory := quasicategory_op
  let : C.op.Quasicategory := quasicategory_op
  let : B.op.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj B).Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj C).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{v}).obj B).Quasicategory := inferInstanceAs B.Quasicategory
  let : ((𝟭 SSet.{v}).obj C).Quasicategory := inferInstanceAs C.Quasicategory
  rw [isColimitDiagram_iff_isLimitDiagram_opposite] at hc ⊢
  rw [oppositeCoconeDiagram_postcomp]
  let eB := SSet.opFunctorCompOpFunctorIso.app B
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  have hnat : SSet.opFunctor.map (SSet.opFunctor.map G) ≫ eC.hom = eB.hom ≫ G :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality G
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso eC.hom) _).1
  rw [Category.assoc, hnat, ← Category.assoc]
  exact hG (oppositeCoconeDiagram c ≫ eB.hom)
    ((isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso eB.hom) _).2 hc)

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_comp_iso_left {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (e : A ≅ B) {f : B ⟶ C} (hf : PresheafAmbient.PreservesSmallColimits.{u} f) :
    PresheafAmbient.PreservesSmallColimits.{u} (e.hom ≫ f) := by
  intro K hK c hc
  rw [← Category.assoc]
  exact hf (c ≫ e.hom)
    ((isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso e.hom) c).2 hc)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.2.2 for presheaf ∞-categories `P(A)`.** Every `u`-small-limit-preserving
functor `F : (printedPresheaves A)ᵒᵖ ⟶ spaces.{u}` is represented by the presheaf
`f = printedOppositeYonedaEmbedding A ≫ F`. -/
theorem exists_representingObject_printedPresheaves (A : SSet.{u})
    (F : (printedPresheaves A).op ⟶ spaces.{u}) (hLim : PreservesSmallLimits.{u, u + 1} F) :
    AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction
        (SSet.opObjEquiv.symm (functionSpaceVertexEquiv _ _
          (printedOppositeYonedaEmbedding A ≫ F)))) := by
  let P := printedPresheaves A
  let f : U₀.{u}.obj A.op ⟶ spaces.{u} := printedOppositeYonedaEmbedding A ≫ F
  let x : P _⦋0⦌ := functionSpaceVertexEquiv _ _ f
  let G₁ : V.{u}.obj P.op ⟶ spaces.{u + 1} := V.{u}.map F ≫ spacesValueUniverseLift.{u}
  let G₂ : V.{u}.obj P.op ⟶ spaces.{u + 1} := printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x)
  let : P.op.Quasicategory := quasicategory_op
  let : (V.{u}.obj P.op).Quasicategory := (quasicategory_ulift_iff P.op).2 inferInstance
  let : (V.{u}.obj P.op).op.Quasicategory := quasicategory_op
  let : spaces.{u + 1}.op.Quasicategory := quasicategory_op
  have hG₁ : PreservesSmallLimits.{u, u + 2} G₁ := by
    intro K hK q hq
    let : FunctorToTypes.Small.{u + 1} K := fun d ↦ by
      let : Small.{u} (K.obj d) := hK d
      exact Small.mk' ((equivShrink _).trans Equiv.ulift.{u + 1}.symm)
    let K₀ : SSet.{u + 1} := FunctorToTypes.shrink.{u + 1} K
    let eK : V.{u}.obj K₀ ≅ K := IndAmbient.shrinkLiftIso.{u + 1, u + 2} K
    let : FunctorToTypes.Small.{u} K₀ := fun d ↦
      small_of_injective ((eK.app d).toEquiv.injective.comp ULift.up_injective)
    let q' : simplicialLeftCone (V.{u}.obj K₀) ⟶ V.{u}.obj P.op :=
      simplicialLeftConeFunctor.map eK.hom ≫ q
    have hq' : IsLimitDiagram q' :=
      (isLimitDiagram_restrict_iff_of_op_cofinal
        (isCofinal_of_isIso (SSet.opFunctor.map eK.hom)) q).1 hq
    let q₀ : simplicialLeftCone K₀ ⟶ P.op :=
      fullyFaithfulSSetULift.preimage ((spacesUliftLeftConeIso K₀).hom ≫ q')
    have hq₀ : liftLeftCone q₀ = q' := by
      rw [liftLeftCone, fullyFaithfulSSetULift.map_preimage, Iso.inv_hom_id_assoc]
    have hq₀Lim : IsLimitDiagram q₀ := (isLimitDiagram_liftLeftCone_iff q₀).1 (hq₀.symm ▸ hq')
    have hFLim : IsLimitDiagram (q₀ ≫ F) := hLim q₀ hq₀Lim
    have hLiftLim : IsLimitDiagram (liftLeftCone (q₀ ≫ F) ≫ spacesValueUniverseLift.{u}) :=
      (isLimitDiagram_spacesValueUniverseLift_iff (q₀ ≫ F)).2 hFLim
    have heq : simplicialLeftConeFunctor.map eK.hom ≫ (q ≫ G₁) =
        liftLeftCone (q₀ ≫ F) ≫ spacesValueUniverseLift.{u} := by
      calc simplicialLeftConeFunctor.map eK.hom ≫ (q ≫ G₁)
          = q' ≫ V.{u}.map F ≫ spacesValueUniverseLift.{u} := by
            dsimp only [G₁, q']; simp only [Category.assoc]
        _ = liftLeftCone q₀ ≫ V.{u}.map F ≫ spacesValueUniverseLift.{u} := by
            rw [hq₀]
        _ = liftLeftCone (q₀ ≫ F) ≫ spacesValueUniverseLift.{u} := by
            simp only [liftLeftCone, CategoryTheory.Functor.map_comp, Category.assoc]
    exact (isLimitDiagram_restrict_iff_of_op_cofinal
      (isCofinal_of_isIso (SSet.opFunctor.map eK.hom)) (q ≫ G₁)).2 (heq.symm ▸ hLiftLim)
  have hG₂ : PreservesSmallLimits.{u, u + 2} G₂ :=
    preservesSmallLimits_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x)
  let eP : PresheafAmbient.presheaves.{u, u + 2} A ≅ (V.{u}.obj P.op).op :=
    V.{u}.mapIso (SSet.opFunctorCompOpFunctorIso.app P).symm ≪≫
      ToposRepresentability.uliftOpIso.{u + 1, u + 2} P.op
  let H₁ : PresheafAmbient.presheaves.{u, u + 2} A ⟶ spaces.{u + 1}.op :=
    eP.hom ≫ SSet.opFunctor.map G₁
  let H₂ : PresheafAmbient.presheaves.{u, u + 2} A ⟶ spaces.{u + 1}.op :=
    eP.hom ≫ SSet.opFunctor.map G₂
  have hH₁ : PresheafAmbient.PreservesSmallColimits.{u} H₁ :=
    preservesSmallColimits_comp_iso_left eP (preservesSmallColimits_op_of_preservesSmallLimits hG₁)
  have hH₂ : PresheafAmbient.PreservesSmallColimits.{u} H₂ :=
    preservesSmallColimits_comp_iso_left eP (preservesSmallColimits_op_of_preservesSmallLimits hG₂)
  have hRes : AreHomotopic (PresheafAmbient.yoneda.{u, u + 2} A ≫ H₁)
      (PresheafAmbient.yoneda.{u, u + 2} A ≫ H₂) := by
    let eA : V.{u}.obj (U₀.{u}.obj A) ≅ (V.{u}.obj (U₀.{u}.obj A.op)).op :=
      V.{u}.mapIso (U₀.{u}.mapIso (SSet.opFunctorCompOpFunctorIso.app A).symm ≪≫
        ToposRepresentability.uliftOpIso.{u, u + 1} A.op) ≪≫
        ToposRepresentability.uliftOpIso.{u + 1, u + 2} (U₀.{u}.obj A.op)
    have hcomm : PresheafAmbient.yoneda.{u, u + 2} A ≫ eP.hom =
        eA.hom ≫ SSet.opFunctor.map (V.{u}.map (printedOppositeYonedaEmbedding A)) := by
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    have hbase : AreHomotopic (V.{u}.map (printedOppositeYonedaEmbedding A) ≫ G₁)
        (V.{u}.map (printedOppositeYonedaEmbedding A) ≫ G₂) := by
      have h1 : V.{u}.map (printedOppositeYonedaEmbedding A) ≫ G₁ =
          V.{u}.map f ≫ spacesValueUniverseLift.{u} := by
        dsimp only [G₁, f]
        rw [← Category.assoc, ← V.{u}.map_comp]
      rw [h1]
      exact (areHomotopic_printedOppositeYonedaRepresentedDiagram A f).symm
    have hbaseOp := (areHomotopic_op hbase).comp_left eA.hom
    have hL : eA.hom ≫ SSet.opFunctor.map (V.{u}.map (printedOppositeYonedaEmbedding A) ≫ G₁) =
        PresheafAmbient.yoneda.{u, u + 2} A ≫ H₁ := by
      rw [SSet.opFunctor.map_comp, ← Category.assoc, ← hcomm, Category.assoc]
    have hR : eA.hom ≫ SSet.opFunctor.map (V.{u}.map (printedOppositeYonedaEmbedding A) ≫ G₂) =
        PresheafAmbient.yoneda.{u, u + 2} A ≫ H₂ := by
      rw [SSet.opFunctor.map_comp, ← Category.assoc, ← hcomm, Category.assoc]
    rwa [hL, hR] at hbaseOp
  have hEq := PresheafAmbient.categoricalEquivalences_yonedaRestriction.{u, u + 2} A
    admitsSmallColimits_op_spaces
  let Csub := PresheafAmbient.colimitPreservingFunctors.{u, u + 2} A spaces.{u + 1}.op
  let : (Csub : SSet.{u + 2}).Quasicategory := fullSubcategory_quasicategory _
  let v₁ : (Csub : SSet.{u + 2}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ H₁, (mem_fullSubcategory_obj_zero _ _).2 (by
      change PresheafAmbient.PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ H₁))
      rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (Csub : SSet.{u + 2}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ _ H₂, (mem_fullSubcategory_obj_zero _ _).2 (by
      change PresheafAmbient.PreservesSmallColimits.{u}
        ((functionSpaceVertexEquiv _ _).symm (functionSpaceVertexEquiv _ _ H₂))
      rwa [Equiv.symm_apply_apply])⟩
  have hImgIso : Nonempty ((mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} A
      spaces.{u + 1}.op)).obj (SSet.HomotopyCategory.mk v₁) ≅
      (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} A
      spaces.{u + 1}.op)).obj (SSet.HomotopyCategory.mk v₂)) := by
    have hIsoClass := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hRes
    obtain ⟨e⟩ := Quotient.exact hIsoClass
    have h1 : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} A
        spaces.{u + 1}.op)).obj (SSet.HomotopyCategory.mk v₁) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (PresheafAmbient.yoneda.{u, u + 2} A ≫ H₁)) :=
      congrArg SSet.HomotopyCategory.mk
        (functionSpaceVertexEquiv_pre (PresheafAmbient.yoneda.{u, u + 2} A) H₁)
    have h2 : (mapHomotopyCategory (PresheafAmbient.yonedaRestriction.{u, u + 2} A
        spaces.{u + 1}.op)).obj (SSet.HomotopyCategory.mk v₂) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv _ _
          (PresheafAmbient.yoneda.{u, u + 2} A ≫ H₂)) :=
      congrArg SSet.HomotopyCategory.mk
        (functionSpaceVertexEquiv_pre (PresheafAmbient.yoneda.{u, u + 2} A) H₂)
    exact ⟨eqToIso h1 ≪≫ e ≪≫ eqToIso h2.symm⟩
  obtain ⟨eImg⟩ := hImgIso
  have hff := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEq)).1
  obtain ⟨ff⟩ := hff.ordinary
  let eSub : SSet.HomotopyCategory.mk v₁ ≅ SSet.HomotopyCategory.mk v₂ := ff.preimageIso eImg
  have hH_hom : AreHomotopic H₁ H₂ := by
    apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    apply Quotient.sound
    exact ⟨(mapHomotopyCategory Csub.ι).mapIso eSub⟩
  have hOp : AreHomotopic (SSet.opFunctor.map G₁) (SSet.opFunctor.map G₂) := by
    have h := hH_hom.comp_left eP.inv
    simpa only [H₁, H₂, Iso.inv_hom_id_assoc] using h
  exact areHomotopic_iff_op.1 hOp

private theorem isIso_of_areHomotopic_spaces {K : SSet.{u + 1}} [K.Quasicategory]
    {F G : K ⟶ spaces.{u}} (h : AreHomotopic F G) {x y : K _⦋0⦌} (e : K.Edge x y)
    (hF : IsIso (SSet.HomotopyCategory.homMk (e.map F))) :
    IsIso (SSet.HomotopyCategory.homMk (e.map G)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  let η := simplicialHomotopyOfCylinder H h₀ h₁
  let T := η.toSimplicialObjectHomotopy
  have hpoint (z : K _⦋0⦌) :
      IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.ofSimplicialObjectHomotopy T z)) := by
    apply (isIso_homMk_iff_same_edge _).1
    have he : (SSet.Edge.ofSimplicialObjectHomotopy T z).edge = cylinderEdge H z := by
      apply SSet.yonedaEquiv.symm.injective
      rw [simplicialHomotopy_component_yoneda η, cylinderEdge, Equiv.symm_apply_apply]
      rfl
    rw [he]
    exact (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH z
  have := hpoint x
  have := hpoint y
  have hn := (SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy T e)).trans
    (SSet.HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.ofSimplicialObjectHomotopy' T e)).symm
  have hcomp : IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.ofSimplicialObjectHomotopy T x) ≫
      SSet.HomotopyCategory.homMk (e.map G)) := by
    rw [← hn]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (SSet.HomotopyCategory.homMk (SSet.Edge.ofSimplicialObjectHomotopy T x))
    (SSet.HomotopyCategory.homMk (e.map G))

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- If `printedCovariantYonedaRestriction a` sends an edge `e : b ⟶ a` in `K` (lifted to `K↑`) to
an equivalence in `spaces`, then `e` admits a section `r : a ⟶ b` in `K.HomotopyCategory` with
`r ≫ e = 𝟙 a`. -/
private theorem exists_section_of_printedCovariantYoneda_isIso {K : SSet.{u}} [K.Quasicategory]
    {a b : K _⦋0⦌} (e : K.Edge b a)
    (he : IsIso (SSet.HomotopyCategory.homMk
      ((SSet.Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq) :
        ((SSet.uliftFunctor.{u + 1, u}).obj K).Edge (ULift.up b) (ULift.up a)).map
        (printedCovariantYonedaRestriction a)))) :
    ∃ r : SSet.HomotopyCategory.mk a ⟶ SSet.HomotopyCategory.mk b,
      r ≫ SSet.HomotopyCategory.homMk e = 𝟙 (SSet.HomotopyCategory.mk a) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj K).Quasicategory := (quasicategory_ulift_iff K).2 inferInstance
  let G := printedCovariantYonedaRestriction a
  let aL : (L.obj K) _⦋0⦌ := ULift.up a
  let P := Over.mk (simplicialUndercategoryProjection
    (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K))
  let Q := Over.mk (pullback.snd pointedSpacesProjection G)
  have hP : leftFibrations P.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hzig : LeftFibrationCovariantZigzag P Q :=
    Relation.EqvGen.symm _ _ (printedCovariantYonedaRestriction_pointUnder_zigzag a)
  obtain ⟨v, hv⟩ := exists_covariantHEquivalence_of_zigzag hP hzig
  have hsec := (CovariantLimitRestriction.covariantHEquivalences_iff_isSectionEquivalence v).1 hv
  obtain ⟨w, hvw, _⟩ := CovariantLimitRestriction.sliceInverse_of_isSectionEquivalence
    v hP hQ (hsec P.hom hP) (hsec Q.hom hQ)
  -- The initial identity vertex of `(K↑)_{a/}`.
  let id_a : (L.obj K).Edge aL aL := SSet.Edge.id aL
  have hidVert_prop : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm id_a.edge = SSet.const aL := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← Category.assoc]
    have hδ1 : simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (1 : Fin 2) := by
      rw [simplicialJoinStdIso_inl]
      exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j; rfl)
    rw [hδ1, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact id_a.src_eq
  let idVert : (simplicialUndercategory (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)).symm
      ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm id_a.edge, hidVert_prop⟩
  have hidVert_proj : P.hom.app (op ⦋0⦌) idVert = aL := by
    change (simplicialUndercategoryProjection (SSet.const aL)).app (op ⦋0⦌) idVert = aL
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv idVert, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv]
    have hv0 : SSet.yonedaEquiv.symm idVert =
        (simplicialUndercategoryHomEquiv (SSet.const aL) Δ[0]).symm
          ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm id_a.edge, hidVert_prop⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply _ _
    rw [hv0, Equiv.apply_symm_apply, ← Category.assoc]
    have hδ0 : simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
        stdSimplex.δ (0 : Fin 2) := by
      rw [simplicialJoinStdIso_inr]
      exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j; rfl)
    rw [hδ0, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact id_a.tgt_eq
  -- Push `idVert` into `Q`, lift the equivalence `G(e)` in `pointedSpaces`, and map back via `w`.
  let q_a : Q.left _⦋0⦌ := v.left.app (op ⦋0⦌) idVert
  have hqa_base : Q.hom.app (op ⦋0⦌) q_a = ULift.up a := by
    have hw := ConcreteCategory.congr_hom (congr_app v.w (op ⦋0⦌)) idVert
    exact hw.trans hidVert_proj
  let p_a := (pullback.fst pointedSpacesProjection G).app (op ⦋0⦌) q_a
  have hpa_proj : pointedSpacesProjection.app (op ⦋0⦌) p_a = G.app (op ⦋0⦌) (ULift.up a) := by
    have hc := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pointedSpacesProjection)
      (g := G)) (op ⦋0⦌)) q_a
    exact hc.trans (congrArg (G.app (op ⦋0⦌)) hqa_base)
  let eL : (L.obj K).Edge (ULift.up b) (ULift.up a) :=
    SSet.Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  let Ge : spaces.{u}.Edge (G.app (op ⦋0⦌) (ULift.up b)) (pointedSpacesProjection.app (op ⦋0⦌) p_a) :=
    (eL.map G).ofEq rfl hpa_proj.symm
  have hGe : IsIso (SSet.HomotopyCategory.homMk Ge) :=
    isIso_homMk_of_same_edge_aux Ge he rfl
  have hlf : IsLeftFibration pointedSpacesProjection.{u} :=
    (isLeftFibration_iff_leftFibrations _).2 leftFibrations_pointedSpacesProjection
  let : (simplicialUndercategory onePointSpaceVertex.{u}).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨p_b, g, hpb, hg_proj, _⟩ :=
    exists_equivalence_lift_at_target_of_isLeftFibration pointedSpacesProjection.{u} hlf Ge hGe
  -- Assemble the lifted edge `gQ : Δ[1] ⟶ Q.left` lying over `eL` with target `q_a`.
  have hcomm : SSet.yonedaEquiv.symm g.edge ≫ pointedSpacesProjection =
      SSet.yonedaEquiv.symm eL.edge ≫ G := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact congrArg SSet.Edge.edge hg_proj
  let gQ : (Δ[1] : SSet.{u + 1}) ⟶ Q.left :=
    pullback.lift (SSet.yonedaEquiv.symm g.edge) (SSet.yonedaEquiv.symm eL.edge) hcomm
  -- Map `gQ` back into `P.left = (K↑)_{a/}` via `w.left`.
  let gP : (Δ[1] : SSet.{u + 1}) ⟶
      simplicialUndercategory (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K) := gQ ≫ w.left
  have hgP_base : gP ≫ simplicialUndercategoryProjection (SSet.const aL) =
      SSet.yonedaEquiv.symm eL.edge := by
    change (gQ ≫ w.left) ≫ P.hom = SSet.yonedaEquiv.symm eL.edge
    rw [Category.assoc, w.w]
    exact pullback.lift_snd ..
  -- The 2-simplex in `L.obj K` encoded by `gP : Δ[1] ⟶ (K↑)_{a/}` gives a composition triangle!
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ L.obj K :=
    (simplicialJoinStdIso 0 1).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const aL) Δ[1] gP).val
  let σ₀ : K _⦋2⦌ := (SSet.yonedaEquiv σ).down
  have hjoin_nat : ∀ (i : Fin 2),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ i) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫
          SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ i)) := by
    intro i
    have h := simplicialJoinStdIso_naturality.{u + 1} (𝟙 ⦋0⦌) (SimplexCategory.δ i)
    have hId : stdSimplex.map (𝟙 ⦋0⦌) = 𝟙 (Δ[0] : SSet.{u + 1}) := stdSimplex.map_id _
    rwa [hId] at h
  have hjoin1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hjoin_nat 0, Iso.inv_hom_id_assoc]
    exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j <;> rfl)
  have hjoin2 : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
    rw [Iso.comp_inv_eq, Category.assoc, hjoin_nat 1, Iso.inv_hom_id_assoc]
    exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j <;> rfl)
  have hface0 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[1] := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
    exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j <;> rfl)
  -- Check the three faces of `σ₀` in `K`:
  -- `d₀ σ₀ = e.edge`, `d₂ σ₀ = r.edge` (an edge `a ⟶ b`), `d₁ σ₀ = (w(v(idVert))).edge` (homotopic to `id_a`).
  have hd0 : K.δ (0 : Fin 3) σ₀ = e.edge := by
    apply ULift.up.inj
    change (L.obj K).δ (0 : Fin 3) (SSet.yonedaEquiv σ) = eL.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [σ]
    rw [← Category.assoc, hface0, ← simplicialUndercategoryProjection_homEquiv, hgP_base,
      Equiv.apply_symm_apply]
  let rEdge : K.Edge a b :=
    SSet.Edge.mk (K.δ (2 : Fin 3) σ₀)
      (by
        apply ULift.up.inj
        change (L.obj K).δ (1 : Fin 2) ((L.obj K).δ (2 : Fin 3) (SSet.yonedaEquiv σ)) = aL
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp]
        have hf : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
            (simplicialJoinStdIso 0 1).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[1] := by
          rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
          change SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
            SSet.stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) = _
          rw [← SSet.stdSimplex.map_comp]
          exact congrArg SSet.stdSimplex.map (by ext j; fin_cases j; rfl)
        rw [← Category.assoc, ← Category.assoc, hf,
          (simplicialUndercategoryHomEquiv _ _ gP).property, SSet.yonedaEquiv_const])
      (by
        have hsim := congrArg (fun f : K _⦋2⦌ ⟶ K _⦋0⦌ ↦ f σ₀)
          (SimplicialObject.δ_comp_δ (X := K) (i := (0 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        change K.δ 0 (K.δ 2 σ₀) = K.δ 1 (K.δ 0 σ₀) at hsim
        rw [hsim, hd0]
        exact e.src_eq)
  -- `d₁ σ₀` represents the vertex `w(v(idVert))` in the fiber over `a`, which is homotopic to `idVert`.
  let wvId : (simplicialUndercategory (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)) _⦋0⦌ :=
    w.left.app (op ⦋0⦌) q_a
  have h1_eq : K.δ (1 : Fin 3) σ₀ =
      (SSet.yonedaEquiv ((simplicialJoinStdIso 0 0).inv ≫
        (simplicialUndercategoryHomEquiv (SSet.const aL) Δ[0]
          (SSet.yonedaEquiv.symm wvId)).val)).down := by
    apply ULift.up.inj
    change (L.obj K).δ (1 : Fin 3) (SSet.yonedaEquiv σ) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    have hδ0gP : stdSimplex.δ (0 : Fin 2) ≫ gP = SSet.yonedaEquiv.symm wvId := by
      apply SSet.yonedaEquiv.injective
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      change (P.left.δ (0 : Fin 2)) (w.left.app (op ⦋1⦌) (SSet.yonedaEquiv gQ)) =
        w.left.app (op ⦋0⦌) q_a
      have hnat := ConcreteCategory.congr_hom (w.left.naturality (SimplexCategory.δ (0 : Fin 2)).op)
        (SSet.yonedaEquiv gQ)
      change w.left.app (op ⦋0⦌) (Q.left.δ (0 : Fin 2) (SSet.yonedaEquiv gQ)) =
        P.left.δ (0 : Fin 2) (w.left.app (op ⦋1⦌) (SSet.yonedaEquiv gQ)) at hnat
      rw [← hnat]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      apply pullback.hom_ext
      · have hgt : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm g.edge =
            SSet.yonedaEquiv.symm p_a := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact g.tgt_eq
        have h1 : SSet.yonedaEquiv.symm (Q.left.δ (0 : Fin 2) (SSet.yonedaEquiv gQ)) =
            stdSimplex.δ (0 : Fin 2) ≫ gQ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
        rw [h1, Category.assoc, pullback.lift_fst, hgt]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact (congrArg ((pullback.fst pointedSpacesProjection G).app (op ⦋0⦌))
          (SSet.yonedaEquiv.apply_symm_apply q_a)).symm
      · have het : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm eL.edge =
            SSet.yonedaEquiv.symm aL := by
          apply SSet.yonedaEquiv.injective
          rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact eL.tgt_eq
        have h1 : SSet.yonedaEquiv.symm (Q.left.δ (0 : Fin 2) (SSet.yonedaEquiv gQ)) =
            stdSimplex.δ (0 : Fin 2) ≫ gQ := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
        rw [h1, Category.assoc, pullback.lift_snd, het]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hqa_base.symm.trans (congrArg ((pullback.snd pointedSpacesProjection G).app (op ⦋0⦌))
          (SSet.yonedaEquiv.apply_symm_apply q_a)).symm
    dsimp only [σ]
    rw [← Category.assoc, hjoin1, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality,
      hδ0gP]
    rfl
  -- Now use the slice homotopy `hvw : v ≫ w ≃ 𝟙 P` on the fiber over `aL`!
  obtain ⟨Hfib, _⟩ := hvw.baseChange (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)
  have hP_id : (Over.pullback (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)).map (𝟙 P) =
      𝟙 _ := (Over.pullback _).map_id _
  -- Lift `idVert` to a vertex of the fiber `pullback P.hom (const aL)`.
  let idFib : (pullback P.hom (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm idVert) (𝟙 Δ[0]) (by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Category.id_comp, SSet.yonedaEquiv_const]
      exact hidVert_proj))
  -- Evaluate the homotopy `Hfib.h` at `idFib` to get an edge in the fiber from `wvId` to `idVert`.
  let γ : (Δ[1] : SSet.{u + 1}) ⟶
      simplicialUndercategory (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K) :=
    CartesianMonoidalCategory.lift (SSet.const idFib) (𝟙 Δ[1]) ≫ Hfib.h ≫ pullback.fst P.hom _
  have hγ_base : γ ≫ simplicialUndercategoryProjection (SSet.const aL) = SSet.const aL := by
    change (CartesianMonoidalCategory.lift (SSet.const idFib) (𝟙 Δ[1]) ≫ Hfib.h ≫
      pullback.fst P.hom _) ≫ P.hom = SSet.const aL
    rw [Category.assoc, Category.assoc, pullback.condition]
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
  have hγ0 : stdSimplex.δ (1 : Fin 2) ≫ γ = SSet.yonedaEquiv.symm wvId := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const idFib) (𝟙 Δ[1]) =
        SSet.yonedaEquiv.symm idFib ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₀, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp [SSet.ι₀, stdSimplex.δ_one_eq_const]
    have hpb : ((Over.pullback (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)).map (v ≫ w)).left ≫
        pullback.fst P.hom (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K) =
        pullback.fst P.hom (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K) ≫ (v ≫ w).left :=
      pullback.lift_fst _ _ _
    have hfst : SSet.yonedaEquiv.symm idFib ≫ pullback.fst P.hom (SSet.const aL) =
        SSet.yonedaEquiv.symm idVert := by
      dsimp only [idFib]
      rw [Equiv.symm_apply_apply, pullback.lift_fst]
      rfl
    dsimp only [γ]
    rw [← Category.assoc, h0, Category.assoc, ← Category.assoc SSet.ι₀, Hfib.h₀,
      hpb, ← Category.assoc, hfst]
    change (SSet.yonedaEquiv.symm idVert ≫ v.left) ≫ w.left = SSet.yonedaEquiv.symm wvId
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv.apply_symm_apply wvId).symm
  have hγ1 : stdSimplex.δ (0 : Fin 2) ≫ γ = SSet.yonedaEquiv.symm idVert := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫
        CartesianMonoidalCategory.lift (SSet.const idFib) (𝟙 Δ[1]) =
        SSet.yonedaEquiv.symm idFib ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.ι₁, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      · simp [SSet.ι₁, stdSimplex.δ_zero_eq_const]
    have hid_left : ((Over.pullback (SSet.const aL : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)).map (𝟙 P)).left = 𝟙 _ := by
      rw [hP_id]; rfl
    dsimp only [γ]
    rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₁, Hfib.h₁, hid_left]
    change SSet.yonedaEquiv.symm idFib ≫ 𝟙 (pullback P.hom (SSet.const aL)) ≫
      pullback.fst P.hom (SSet.const aL) = SSet.yonedaEquiv.symm idVert
    rw [Category.id_comp]
    dsimp only [idFib]
    rw [Equiv.symm_apply_apply, pullback.lift_fst]
    rfl
  -- Convert `γ : Δ[1] ⟶ (K↑)_{a/}` into a 2-simplex `τ₀` in `K` witnessing `homMk (d₁ σ₀) = 𝟙 a`!
  let τ : (Δ[2] : SSet.{u + 1}) ⟶ L.obj K :=
    (simplicialJoinStdIso 0 1).inv ≫
      (simplicialUndercategoryHomEquiv (SSet.const aL) Δ[1] γ).val
  let τ₀ : K _⦋2⦌ := (SSet.yonedaEquiv τ).down
  have hτ0 : K.δ (0 : Fin 3) τ₀ = (SSet.Edge.id a).edge := by
    apply ULift.up.inj
    change (L.obj K).δ (0 : Fin 3) (SSet.yonedaEquiv τ) = id_a.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, hface0, ← simplicialUndercategoryProjection_homEquiv, hγ_base]
    change (L.obj K).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op aL =
      (L.obj K).map (SimplexCategory.σ (0 : Fin 1)).op aL
    have hσ0 : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (0 : Fin 1) := by
      ext j; fin_cases j <;> rfl
    rw [hσ0]
  have hτ2 : K.δ (2 : Fin 3) τ₀ = K.δ (1 : Fin 3) σ₀ := by
    rw [h1_eq]
    apply ULift.up.inj
    change (L.obj K).δ (2 : Fin 3) (SSet.yonedaEquiv τ) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, hjoin2, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, hγ0]
    rfl
  have hτ1 : K.δ (1 : Fin 3) τ₀ = (SSet.Edge.id a).edge := by
    apply ULift.up.inj
    change (L.obj K).δ (1 : Fin 3) (SSet.yonedaEquiv τ) = id_a.edge
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [τ]
    rw [← Category.assoc, hjoin1, Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, hγ1]
    have hv0 : SSet.yonedaEquiv.symm idVert =
        (simplicialUndercategoryHomEquiv (SSet.const aL) Δ[0]).symm
          ⟨(simplicialJoinStdIso 0 0).hom ≫ SSet.yonedaEquiv.symm id_a.edge, hidVert_prop⟩ := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      exact simplicialUndercategoryVertexEquiv_symm_apply _ _
    rw [hv0, Equiv.apply_symm_apply, Iso.inv_hom_id_assoc, Equiv.apply_symm_apply]
  let d1Edge : K.Edge a a :=
    SSet.Edge.mk (K.δ (1 : Fin 3) σ₀)
      (by
        have h := congrArg (fun f : K _⦋2⦌ ⟶ K _⦋0⦌ ↦ f σ₀)
          (SimplicialObject.δ_comp_δ (X := K) (i := (1 : Fin 2)) (j := (1 : Fin 2)) (by decide))
        change K.δ 1 (K.δ 2 σ₀) = K.δ 1 (K.δ 1 σ₀) at h
        rw [← h]; exact rEdge.src_eq)
      (by
        have h := congrArg (fun f : K _⦋2⦌ ⟶ K _⦋0⦌ ↦ f σ₀)
          (SimplicialObject.δ_comp_δ (X := K) (i := (0 : Fin 2)) (j := (0 : Fin 2)) (by decide))
        change K.δ 0 (K.δ 1 σ₀) = K.δ 0 (K.δ 0 σ₀) at h
        rw [h, hd0]; exact e.tgt_eq)
  have hcomp1 : SSet.Edge.CompStruct rEdge e d1Edge :=
    SSet.Edge.CompStruct.mk σ₀ rfl hd0 rfl
  have hcomp2 : SSet.Edge.CompStruct d1Edge (SSet.Edge.id a) (SSet.Edge.id a) :=
    SSet.Edge.CompStruct.mk τ₀ hτ2 hτ0 hτ1
  refine ⟨SSet.HomotopyCategory.homMk rEdge, ?_⟩
  rw [SSet.HomotopyCategory.homMk_comp_homMk hcomp1]
  have h2 := SSet.HomotopyCategory.homMk_comp_homMk hcomp2
  rw [SSet.HomotopyCategory.homMk_id, Category.comp_id] at h2
  exact h2

private theorem areHomotopic_ulift_V {A B : SSet.{u + 1}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) : AreHomotopic (V.{u}.map f) (V.{u}.map g) := by
  let : (V.{u}.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  let e1 : V.{u}.obj (Δ[1] : SSet.{u + 1}) ≅ (Δ[1] : SSet.{u + 2}) :=
    NatIso.ofComponents (fun _ ↦ Equiv.toIso
      (Equiv.ulift.trans (stdSimplex.objEquiv.trans stdSimplex.objEquiv.symm)))
      (by intro _ _ _; apply ConcreteCategory.hom_ext; intro _; rfl)
  let H' : V.{u}.obj A ⊗ Δ[1] ⟶ V.{u}.obj B :=
    (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv) ≫
      Functor.LaxMonoidal.μ V.{u} A Δ[1] ≫ V.{u}.map H
  have hμ_inv : ∀ (X Y : SSet.{u + 1}),
      Functor.LaxMonoidal.μ V.{u} X Y ≫ (Functor.Monoidal.μIso V.{u} X Y).inv = 𝟙 _ :=
    fun X Y ↦ Iso.hom_inv_id _
  have hH'₀ : SSet.ι₀ ≫ H' = V.{u}.map f := by
    have hpt : SSet.ι₀ ≫ (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv) ≫
        Functor.LaxMonoidal.μ V.{u} A Δ[1] = V.{u}.map SSet.ι₀ := by
      apply (cancel_mono (Functor.Monoidal.μIso V.{u} A Δ[1]).inv).1
      rw [Category.assoc, Category.assoc, hμ_inv, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
            CartesianMonoidalCategory.fst _ _ = V.{u}.map (CartesianMonoidalCategory.fst _ _) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst V.{u} A Δ[1]).symm
        rw [Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
            CartesianMonoidalCategory.snd _ _ = V.{u}.map (CartesianMonoidalCategory.snd _ _) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd V.{u} A Δ[1]).symm
        rw [Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
    dsimp only [H']
    rw [← Category.assoc, ← Category.assoc, show (SSet.ι₀ ≫
      (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv)) ≫
      Functor.LaxMonoidal.μ V.{u} A Δ[1] = V.{u}.map SSet.ι₀ by rw [Category.assoc, hpt],
      ← V.{u}.map_comp, h₀]
  have hH'₁ : SSet.ι₁ ≫ H' = V.{u}.map g := by
    have hpt : SSet.ι₁ ≫ (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv) ≫
        Functor.LaxMonoidal.μ V.{u} A Δ[1] = V.{u}.map SSet.ι₁ := by
      apply (cancel_mono (Functor.Monoidal.μIso V.{u} A Δ[1]).inv).1
      rw [Category.assoc, Category.assoc, hμ_inv, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
            CartesianMonoidalCategory.fst _ _ = V.{u}.map (CartesianMonoidalCategory.fst _ _) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst V.{u} A Δ[1]).symm
        rw [Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
      · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
            CartesianMonoidalCategory.snd _ _ = V.{u}.map (CartesianMonoidalCategory.snd _ _) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd V.{u} A Δ[1]).symm
        rw [Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
    dsimp only [H']
    rw [← Category.assoc, ← Category.assoc, show (SSet.ι₁ ≫
      (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv)) ≫
      Functor.LaxMonoidal.μ V.{u} A Δ[1] = V.{u}.map SSet.ι₁ by rw [Category.assoc, hpt],
      ← V.{u}.map_comp, h₁]
  have hEq : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H' := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro x
    let x₀ : A _⦋0⦌ := ULift.down x
    have hx := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH x₀
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (SSet.Edge.mk' (cylinderEdge H x₀))).1 hx
    have hedge : cylinderEdge H' x = ULift.up (cylinderEdge H x₀) := by
      unfold cylinderEdge
      have hcomm : IntervalCorrespondence.intervalEdge x ≫
          (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv) ≫
          Functor.LaxMonoidal.μ V.{u} A Δ[1] =
          e1.inv ≫ V.{u}.map (IntervalCorrespondence.intervalEdge x₀) := by
        apply (cancel_mono (Functor.Monoidal.μIso V.{u} A Δ[1]).inv).1
        rw [Category.assoc, Category.assoc, hμ_inv, Category.comp_id]
        apply CartesianMonoidalCategory.hom_ext
        · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
              CartesianMonoidalCategory.fst _ _ = V.{u}.map (CartesianMonoidalCategory.fst _ _) := by
            rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst V.{u} A Δ[1]).symm
          rw [Category.assoc, Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        · have hμ : (Functor.Monoidal.μIso V.{u} A Δ[1]).inv ≫
              CartesianMonoidalCategory.snd _ _ = V.{u}.map (CartesianMonoidalCategory.snd _ _) := by
            rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd V.{u} A Δ[1]).symm
          rw [Category.assoc, Category.assoc, Category.assoc, hμ, ← V.{u}.map_comp]
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      dsimp only [H']
      rw [← Category.assoc, ← Category.assoc, show (IntervalCorrespondence.intervalEdge x ≫
        (𝟙 (V.{u}.obj A) ⊗ₘ e1.inv)) ≫
        Functor.LaxMonoidal.μ V.{u} A Δ[1] =
        e1.inv ≫ V.{u}.map (IntervalCorrespondence.intervalEdge x₀) by rw [Category.assoc, hcomm],
        Category.assoc, ← V.{u}.map_comp]
      rfl
    let eUp : (V.{u}.obj B).Edge _ _ :=
      SSet.Edge.mk (ULift.up (cylinderEdge H x₀))
        (congrArg ULift.up (SSet.Edge.mk' (cylinderEdge H x₀)).src_eq)
        (congrArg ULift.up (SSet.Edge.mk' (cylinderEdge H x₀)).tgt_eq)
    have hUpIso : IsIso (SSet.HomotopyCategory.homMk eUp) := by
      refine (isIso_homMk_iff_nonempty_invStruct eUp).2 ⟨{
        inv := SSet.Edge.mk (ULift.up inv.inv.edge)
          (congrArg ULift.up inv.inv.src_eq) (congrArg ULift.up inv.inv.tgt_eq)
        homInvId := SSet.Edge.CompStruct.mk (ULift.up inv.homInvId.simplex)
          (congrArg ULift.up inv.homInvId.d₂)
          (congrArg ULift.up inv.homInvId.d₀)
          (congrArg ULift.up inv.homInvId.d₁)
        invHomId := SSet.Edge.CompStruct.mk (ULift.up inv.invHomId.simplex)
          (congrArg ULift.up inv.invHomId.d₂)
          (congrArg ULift.up inv.invHomId.d₀)
          (congrArg ULift.up inv.invHomId.d₁) }⟩
    exact isIso_homMk_of_same_edge_aux (SSet.Edge.mk' (cylinderEdge H' x)) hUpIso hedge.symm
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (isoClass_of_equivalenceCylinder H' hH'₀ hH'₁ hEq)

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.5.2.2 for localizations of presheaf ∞-categories.**
Let `L : P(A) ⟶ X` be a localization with fully faithful right adjoint `R : X ⟶ P(A)`.
Every `u`-small-limit-preserving functor `F : Xᵒᵖ ⟶ spaces.{u}` is represented by an object
`U ∈ X`. -/
theorem exists_representingObject_of_localization {A : SSet.{u}} {X : SSet.{u + 1}}
    [X.Quasicategory] {L : printedPresheaves A ⟶ X} {R : X ⟶ printedPresheaves A}
    (adj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (F : X.op ⟶ spaces.{u}) (hLim : PreservesSmallLimits.{u, u + 1} F) :
    ∃ U : X _⦋0⦌,
      AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u})
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
  let P := printedPresheaves A
  let : P.op.Quasicategory := quasicategory_op
  let : X.op.Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj P).Quasicategory := quasicategory_op
  let : ((SSet.opFunctor ⋙ SSet.opFunctor).obj X).Quasicategory := quasicategory_op
  let : ((𝟭 SSet.{u + 1}).obj P).Quasicategory := inferInstanceAs P.Quasicategory
  let : ((𝟭 SSet.{u + 1}).obj X).Quasicategory := inferInstanceAs X.Quasicategory
  -- Step 1: `Lᵒᵖ ≫ F` preserves `u`-small limits, hence is represented by some `x ∈ P`.
  have hLopLim : PreservesSmallLimits.{u, u + 1} (SSet.opFunctor.map L) := by
    intro K _ q hq
    rw [isLimitDiagram_iff_isColimitDiagram_opposite] at hq ⊢
    have hcomp : oppositeLimitConeDiagram (q ≫ SSet.opFunctor.map L) =
        oppositeLimitConeDiagram q ≫ SSet.opFunctor.map (SSet.opFunctor.map L) := by
      unfold oppositeLimitConeDiagram
      rw [SSet.opFunctor.map_comp, Category.assoc]
    rw [hcomp]
    let eP := SSet.opFunctorCompOpFunctorIso.app P
    let eX := SSet.opFunctorCompOpFunctorIso.app X
    have hnat : SSet.opFunctor.map (SSet.opFunctor.map L) ≫ eX.hom = eP.hom ≫ L :=
      SSet.opFunctorCompOpFunctorIso.hom.naturality L
    apply (isColimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso eX.hom) _).1
    rw [Category.assoc, hnat, ← Category.assoc]
    exact adj.isColimitDiagram_comp _
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eP.hom) _).2 hq)
  let LF : P.op ⟶ spaces.{u} := SSet.opFunctor.map L ≫ F
  have hLF : PreservesSmallLimits.{u, u + 1} LF := preservesSmallLimits_comp hLopLim hLim
  let x : P _⦋0⦌ := functionSpaceVertexEquiv _ _ (printedOppositeYonedaEmbedding A ≫ LF)
  have hRepP : AreHomotopic (V.{u}.map LF ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x)) :=
    exists_representingObject_printedPresheaves A LF hLF
  -- Step 2: Show the unit component `η_x : x ⟶ R(L(x))` is an equivalence in `P`.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 adj
  have hLη : IsIso (SSet.HomotopyCategory.homMk ((η.component x).map L)) :=
    unit_inverted_by_localization η hη hR x
  let ηx : P.Edge x (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)) := η.component x
  have hδ0 : ∀ (s : P _⦋1⦌), P.op.δ (0 : Fin 2) (SSet.opObjEquiv.symm s) =
      SSet.opObjEquiv.symm (P.δ (1 : Fin 2) s) := by
    intro s
    change SSet.opObjEquiv.symm (P.map (SimplexCategory.rev.map (SimplexCategory.δ 0)).op s) = _
    have : SimplexCategory.rev.map (SimplexCategory.δ (0 : Fin 2)) = SimplexCategory.δ 1 := by
      ext j; fin_cases j; rfl
    rw [this]; rfl
  have hδ1 : ∀ (s : P _⦋1⦌), P.op.δ (1 : Fin 2) (SSet.opObjEquiv.symm s) =
      SSet.opObjEquiv.symm (P.δ (0 : Fin 2) s) := by
    intro s
    change SSet.opObjEquiv.symm (P.map (SimplexCategory.rev.map (SimplexCategory.δ 1)).op s) = _
    have : SimplexCategory.rev.map (SimplexCategory.δ (1 : Fin 2)) = SimplexCategory.δ 0 := by
      ext j; fin_cases j; rfl
    rw [this]; rfl
  let ηx_op : P.op.Edge (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)))
      (SSet.opObjEquiv.symm x) :=
    SSet.Edge.mk (SSet.opObjEquiv.symm ηx.edge)
      ((hδ1 _).trans (congrArg SSet.opObjEquiv.symm ηx.tgt_eq))
      ((hδ0 _).trans (congrArg SSet.opObjEquiv.symm ηx.src_eq))
  have hLη_op : IsIso (SSet.HomotopyCategory.homMk (ηx_op.map (SSet.opFunctor.map L))) := by
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (ηx.map L)).1 hLη
    have hδX : ∀ {n : ℕ} (i : Fin (n + 2)) (s : X _⦋n + 1⦌),
        X.op.δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (X.δ i.rev s) := by
      intro n i s
      change SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op s) = _
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
        ext j; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
      rw [hrev]; rfl
    have hσX : ∀ (a : X _⦋0⦌),
        SSet.opObjEquiv.symm (SSet.Edge.id a).edge = (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge := by
      intro a
      change SSet.opObjEquiv.symm (X.map (SimplexCategory.σ (0 : Fin 1)).op a) =
        SSet.opObjEquiv.symm (X.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a)
      congr 1
      have : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 := by
        ext j; fin_cases j <;> rfl
      rw [this]; rfl
    let invOp : X.op.Edge _ _ :=
      SSet.Edge.mk (SSet.opObjEquiv.symm inv.inv.edge)
        ((hδX 1 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.tgt_eq))
        ((hδX 0 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.src_eq))
    have hinvStruct : SSet.Edge.InvStruct (ηx_op.map (SSet.opFunctor.map L)) :=
      { inv := invOp
        homInvId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.invHomId.simplex)
          ((hδX 2 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₀))
          ((hδX 0 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₂))
          ((hδX 1 _).trans ((congrArg SSet.opObjEquiv.symm inv.invHomId.d₁).trans (hσX _)))
        invHomId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.homInvId.simplex)
          ((hδX 2 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₀))
          ((hδX 0 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₂))
          ((hδX 1 _).trans ((congrArg SSet.opObjEquiv.symm inv.homInvId.d₁).trans (hσX _))) }
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨hinvStruct⟩
  let ηx_op_L : (V.{u}.obj P.op).Edge
      (ULift.up (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x))))
      (ULift.up (SSet.opObjEquiv.symm x)) :=
    SSet.Edge.mk (ULift.up ηx_op.edge) (congrArg ULift.up ηx_op.src_eq)
      (congrArg ULift.up ηx_op.tgt_eq)
  have hLF_iso : IsIso (SSet.HomotopyCategory.homMk
      (ηx_op_L.map (V.{u}.map LF ≫ spacesValueUniverseLift.{u}))) := by
    have hF_iso : IsIso (SSet.HomotopyCategory.homMk (ηx_op.map LF)) := by
      change IsIso ((mapHomotopyCategory F).map
        (SSet.HomotopyCategory.homMk (ηx_op.map (SSet.opFunctor.map L))))
      infer_instance
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct (ηx_op.map LF)).1 hF_iso
    let : (V.{u}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff spaces.{u}).2 inferInstance
    let eV : (V.{u}.obj spaces.{u}).Edge _ _ := ηx_op_L.map (V.{u}.map LF)
    have hV_iso : IsIso (SSet.HomotopyCategory.homMk eV) := by
      refine (isIso_homMk_iff_nonempty_invStruct eV).2 ⟨{
        inv := SSet.Edge.mk (ULift.up inv.inv.edge)
          (congrArg ULift.up inv.inv.src_eq) (congrArg ULift.up inv.inv.tgt_eq)
        homInvId := SSet.Edge.CompStruct.mk (ULift.up inv.homInvId.simplex)
          (congrArg ULift.up inv.homInvId.d₂) (congrArg ULift.up inv.homInvId.d₀)
          (congrArg ULift.up inv.homInvId.d₁)
        invHomId := SSet.Edge.CompStruct.mk (ULift.up inv.invHomId.simplex)
          (congrArg ULift.up inv.invHomId.d₂) (congrArg ULift.up inv.invHomId.d₀)
          (congrArg ULift.up inv.invHomId.d₁) }⟩
    change IsIso ((mapHomotopyCategory spacesValueUniverseLift.{u}).map
      (SSet.HomotopyCategory.homMk eV))
    infer_instance
  let : (V.{u}.obj P.op).Quasicategory := (quasicategory_ulift_iff P.op).2 inferInstance
  have hRep_iso : IsIso (SSet.HomotopyCategory.homMk
      (ηx_op_L.map (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm x)))) :=
    isIso_of_areHomotopic_spaces hRepP ηx_op_L hLF_iso
  obtain ⟨r_op, hr_op⟩ := exists_section_of_printedCovariantYoneda_isIso ηx_op hRep_iso
  -- Transport `r_op` in `P.op.HomotopyCategory` back to a retraction `r : R(L(x)) ⟶ x` in `P.HomotopyCategory`.
  obtain ⟨r₀, hr₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
    ((homotopyCategoryIsoEdgeHomotopyCategory P.op).hom.toFunctor.map r_op)
  let rEdge_op : P.op.Edge (SSet.opObjEquiv.symm x)
      (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x))) := SSet.Edge.ofTruncated r₀
  have hrEdge_op : SSet.HomotopyCategory.homMk rEdge_op = r_op := by
    apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory P.op)).fullyFaithfulFunctor.map_injective
    change (homotopyCategoryIsoEdgeHomotopyCategory P.op).hom.toFunctor.map
      (SSet.HomotopyCategory.homMk rEdge_op) = _
    rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
    exact hr₀
  let rEdge : P.Edge (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)) x :=
    SSet.Edge.mk (SSet.opObjEquiv rEdge_op.edge)
      (by
        have h := congrArg SSet.opObjEquiv ((hδ0 (SSet.opObjEquiv rEdge_op.edge)).symm.trans
          (by simpa only [Equiv.symm_apply_apply] using rEdge_op.tgt_eq))
        simpa only [Equiv.apply_symm_apply] using h)
      (by
        have h := congrArg SSet.opObjEquiv ((hδ1 (SSet.opObjEquiv rEdge_op.edge)).symm.trans
          (by simpa only [Equiv.symm_apply_apply] using rEdge_op.src_eq))
        simpa only [Equiv.apply_symm_apply] using h)
  have hηr : SSet.HomotopyCategory.homMk ηx ≫ SSet.HomotopyCategory.homMk rEdge =
      𝟙 (SSet.HomotopyCategory.mk x) := by
    rw [← hrEdge_op] at hr_op
    have htr : SSet.Truncated.HomotopyCategory₂.homMk rEdge_op.toTruncated ≫
        SSet.Truncated.HomotopyCategory₂.homMk ηx_op.toTruncated =
        SSet.Truncated.HomotopyCategory₂.homMk (SSet.Edge.id (SSet.opObjEquiv.symm x)).toTruncated := by
      have hm := congrArg (homotopyCategoryIsoEdgeHomotopyCategory P.op).hom.toFunctor.map hr_op
      rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
        homotopyCategoryIsoEdgeHomotopyCategory_hom_map,
        homotopyCategoryIsoEdgeHomotopyCategory_hom_map] at hm
      exact hm
    let c := SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac htr)
    have hδP : ∀ {n : ℕ} (i : Fin (n + 2)) (s : P _⦋n + 1⦌),
        P.op.δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (P.δ i.rev s) := by
      intro n i s
      change SSet.opObjEquiv.symm (P.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op s) = _
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
        ext j; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
      rw [hrev]; rfl
    have hσP : ∀ (a : P _⦋0⦌),
        SSet.opObjEquiv (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge = (SSet.Edge.id a).edge := by
      intro a
      change P.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a =
        P.map (SimplexCategory.σ (0 : Fin 1)).op a
      have : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 := by
        ext j; fin_cases j <;> rfl
      rw [this]; rfl
    have hcomp : SSet.Edge.CompStruct ηx rEdge (SSet.Edge.id x) :=
      SSet.Edge.CompStruct.mk (SSet.opObjEquiv c.simplex)
        (by
          have h := congrArg SSet.opObjEquiv ((hδP 0 (SSet.opObjEquiv c.simplex)).symm.trans
            (by simpa only [Equiv.symm_apply_apply] using c.d₀))
          rw [show Fin.rev (0 : Fin 3) = 2 from rfl] at h
          change P.δ 2 (SSet.opObjEquiv c.simplex) = SSet.opObjEquiv (SSet.opObjEquiv.symm ηx.edge) at h
          rwa [Equiv.apply_symm_apply] at h)
        (by
          have h := congrArg SSet.opObjEquiv ((hδP 2 (SSet.opObjEquiv c.simplex)).symm.trans
            (by simpa only [Equiv.symm_apply_apply] using c.d₂))
          rw [show Fin.rev (2 : Fin 3) = 0 from rfl] at h
          exact h)
        (by
          have h := congrArg SSet.opObjEquiv ((hδP 1 (SSet.opObjEquiv c.simplex)).symm.trans
            (by simpa only [Equiv.symm_apply_apply] using c.d₁))
          rw [show Fin.rev (1 : Fin 3) = 1 from rfl] at h
          simpa only [Equiv.apply_symm_apply, hσP] using h)
    exact (SSet.HomotopyCategory.homMk_comp_homMk hcomp).trans (SSet.HomotopyCategory.homMk_id x)
  -- By the ordinary adjunction `ho(L) ⊣ ho(R)` with `ho(R)` fully faithful, `r ≫ η_x = 𝟙 (R(L(x)))`!
  let aOrd := ordinaryAdjunction η hη
  have hrη : SSet.HomotopyCategory.homMk rEdge ≫ SSet.HomotopyCategory.homMk ηx =
      𝟙 (SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x))) := by
    let U₀ := L.app (op ⦋0⦌) x
    have hη_eq : aOrd.unit.app (SSet.HomotopyCategory.mk x) = SSet.HomotopyCategory.homMk ηx :=
      ordinaryAdjunction_unit_app η hη x
    have hbij := (aOrd.homEquiv (SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) U₀))
      (SSet.HomotopyCategory.mk U₀))
    have hLη' : IsIso ((mapHomotopyCategory L).map (SSet.HomotopyCategory.homMk ηx)) := hLη
    have hLR_cancel : ∀ g₁ g₂ : SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) U₀) ⟶
        SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) U₀),
        SSet.HomotopyCategory.homMk ηx ≫ g₁ = SSet.HomotopyCategory.homMk ηx ≫ g₂ → g₁ = g₂ := by
      intro g₁ g₂ hg
      apply (aOrd.homEquiv (SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) U₀))
        (SSet.HomotopyCategory.mk U₀)).symm.injective
      apply (cancel_epi ((mapHomotopyCategory L).map (SSet.HomotopyCategory.homMk ηx))).1
      rw [← aOrd.homEquiv_naturality_left_symm, ← aOrd.homEquiv_naturality_left_symm, hg]
    apply hLR_cancel
    rw [← Category.assoc, hηr, Category.id_comp, Category.comp_id]
  let eη : SSet.HomotopyCategory.mk x ≅
      SSet.HomotopyCategory.mk (R.app (op ⦋0⦌) (L.app (op ⦋0⦌) x)) :=
    { hom := SSet.HomotopyCategory.homMk ηx
      inv := SSet.HomotopyCategory.homMk rEdge
      hom_inv_id := hηr
      inv_hom_id := hrη }
  -- Step 3: Transport `hRepP` along `eη` and pull back along `Rᵒᵖ`.
  let U : X _⦋0⦌ := L.app (op ⦋0⦌) x
  refine ⟨U, ?_⟩
  have hRepP' : AreHomotopic (V.{u}.map LF ≫ spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) U))) := by
    -- Opposite isomorphism in `P.op.HomotopyCategory`.
    have hiso_op : Nonempty (SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm x) ≅
        SSet.HomotopyCategory.mk (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) U))) := by
      have : IsIso (SSet.HomotopyCategory.homMk ηx) := ⟨⟨SSet.HomotopyCategory.homMk rEdge, hηr, hrη⟩⟩
      obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct ηx).1 this
      have hδP : ∀ {n : ℕ} (i : Fin (n + 2)) (s : P _⦋n + 1⦌),
          P.op.δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (P.δ i.rev s) := by
        intro n i s
        change SSet.opObjEquiv.symm (P.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op s) = _
        have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
          ext j; simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
        rw [hrev]; rfl
      have hσP : ∀ (a : P _⦋0⦌),
          SSet.opObjEquiv.symm (SSet.Edge.id a).edge = (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge := by
        intro a
        change SSet.opObjEquiv.symm (P.map (SimplexCategory.σ (0 : Fin 1)).op a) =
          SSet.opObjEquiv.symm (P.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a)
        congr 1
        have : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 := by
          ext j; fin_cases j <;> rfl
        rw [this]
        rfl
      let eba : P.op.Edge (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) U)) :=
        SSet.Edge.mk (SSet.opObjEquiv.symm inv.inv.edge)
          ((hδP 1 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.tgt_eq))
          ((hδP 0 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.src_eq))
      have hinvS : SSet.Edge.InvStruct eba :=
        { inv := ηx_op
          homInvId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.homInvId.simplex)
            ((hδP 2 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₀))
            ((hδP 0 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₂))
            ((hδP 1 _).trans ((congrArg SSet.opObjEquiv.symm inv.homInvId.d₁).trans (hσP _)))
          invHomId := SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.invHomId.simplex)
            ((hδP 2 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₀))
            ((hδP 0 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₂))
            ((hδP 1 _).trans ((congrArg SSet.opObjEquiv.symm inv.invHomId.d₁).trans (hσP _))) }
      have : IsIso (SSet.HomotopyCategory.homMk eba) :=
        (isIso_homMk_iff_nonempty_invStruct eba).2 ⟨hinvS⟩
      exact ⟨asIso (SSet.HomotopyCategory.homMk eba)⟩
    obtain ⟨eop⟩ := hiso_op
    exact hRepP.trans (areHomotopic_printedCovariantYonedaRestriction_of_iso eop)
  -- Precompose with `V.map (opFunctor.map R)`.
  have hPulled := hRepP'.comp_left (V.{u}.map (SSet.opFunctor.map R))
  -- Show `R ≫ L ≃ 𝟙 X` via the counit of the localization adjunction.
  have hRL : AreHomotopic (R ≫ L) (𝟙 X) := by
    obtain ⟨ηop, hηop⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 adj.op
    have hε : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder ηop.opCounit.h := by
      simpa only [id_whiskerRight, Category.id_comp] using
        ηop.isEquivalenceCylinder_whisker_opCounit hηop hR (𝟙 X)
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (isoClass_of_equivalenceCylinder ηop.opCounit.h ηop.opCounit.h₀ ηop.opCounit.h₁ hε)
  have hRL_op : AreHomotopic (SSet.opFunctor.map R ≫ SSet.opFunctor.map L) (𝟙 X.op) := by
    have h := areHomotopic_op hRL
    rwa [SSet.opFunctor.map_comp, SSet.opFunctor.map_id] at h
  have hLHS : AreHomotopic (V.{u}.map (SSet.opFunctor.map R) ≫ V.{u}.map LF ≫ spacesValueUniverseLift.{u})
      (V.{u}.map F ≫ spacesValueUniverseLift.{u}) := by
    have h1 : V.{u}.map (SSet.opFunctor.map R) ≫ V.{u}.map LF ≫ spacesValueUniverseLift.{u} =
        V.{u}.map ((SSet.opFunctor.map R ≫ SSet.opFunctor.map L) ≫ F) ≫ spacesValueUniverseLift.{u} := by
      dsimp only [LF]
      rw [← Category.assoc, ← V.{u}.map_comp, Category.assoc]
    rw [h1]
    have h2 : AreHomotopic ((SSet.opFunctor.map R ≫ SSet.opFunctor.map L) ≫ F) F := by
      simpa only [Category.id_comp] using hRL_op.comp_right F
    have h3 : AreHomotopic (V.{u}.map ((SSet.opFunctor.map R ≫ SSet.opFunctor.map L) ≫ F))
        (V.{u}.map F) := areHomotopic_ulift_V h2
    exact h3.comp_right spacesValueUniverseLift.{u}
  have hRHS : AreHomotopic
      (V.{u}.map (SSet.opFunctor.map R) ≫
        printedCovariantYonedaRestriction (SSet.opObjEquiv.symm (R.app (op ⦋0⦌) U)))
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) :=
    areHomotopic_comp_printedCovariantYonedaRestriction_of_isFullyFaithful
      (SSet.opFunctor.map R) (SimplicialMap.isFullyFaithful_op hR) (SSet.opObjEquiv.symm U)
  exact hLHS.symm.trans (hPulled.trans hRHS)

private def uliftSelfIso (Y : SSet.{u + 1}) :
    (SSet.uliftFunctor.{u + 1, u + 1}).obj Y ≅ Y :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.{u + 1, u + 1}.toIso) (by intros; rfl)

/-- **HTT Proposition 5.5.2.2 for ∞-topoi.** Every `u`-small-limit-preserving functor
`F : Xᵒᵖ ⟶ spaces.{u}` on an ∞-topos `X` (`IsInfinityTopos.{u, u + 1} X`) is represented by an
object `U ∈ X`. -/
theorem exists_representingObject_of_isInfinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (F : X.op ⟶ spaces.{u}) (hLim : PreservesSmallLimits.{u, u + 1} F) :
    ∃ U : X _⦋0⦌,
      AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u})
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
  obtain ⟨A, _, L, R, adj, hR, _, _⟩ := hX
  let e : PresheafAmbient.presheaves.{u, u + 1} A ≅ printedPresheaves A :=
    uliftSelfIso (printedPresheaves A)
  let L' : printedPresheaves A ⟶ X := e.inv ≫ L
  let R' : X ⟶ printedPresheaves A := R ≫ e.hom
  have hadj_e : IsQuasicategoryLeftAdjoint e.inv e.hom :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
      (by rw [Iso.hom_inv_id]; exact AreHomotopic.refl _)
  have hadj' : IsQuasicategoryLeftAdjoint L' R' :=
    isQuasicategoryLeftAdjoint_comp _ _ _ _ hadj_e adj
  have hR' : SimplicialMap.IsFullyFaithful R' := by
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
    intro a b
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1 hR a b
    have h2 : SimplicialMap.IsFullyFaithful e.hom :=
      ((SimplicialMap.isGeometricEquivalence_iff e.hom).1
        (SimplicialMap.IsCategoricalEquivalence.of_isIso e.hom)).1
    have h3 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
      h2 (R.app (op ⦋0⦌) a) (R.app (op ⦋0⦌) b)
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (R.app (op ⦋0⦌) a) (R.app (op ⦋0⦌) b)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace
        (e.hom.app (op ⦋0⦌) (R.app (op ⦋0⦌) a)) (e.hom.app (op ⦋0⦌) (R.app (op ⦋0⦌) b))).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    let : (LeanFormalizations.Quasicategories.rightMappingSpace (R'.app (op ⦋0⦌) a) (R'.app (op ⦋0⦌) b)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    rw [← isIso_toKanHomotopyCategory_map_iff_of_kan] at h1 h3 ⊢
    rw [CategoryTheory.Functor.map_comp]
    infer_instance
  exact exists_representingObject_of_localization hadj' hR' F hLim

/-- **Steps 2–3 of HTT Lemma 6.3.5.25.** Every large-space-valued sheaf
`F ∈ LargeUniverseToposSheaves.largeSheaves.{u} X` on an ∞-topos `X` whose values at all vertices
of `X` are essentially `u`-small is represented by an object `U ∈ X`. -/
theorem exists_representingObject_largeSpaceSheaf_of_essentiallySmall
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    (F : ((SSet.uliftFunctor.{u + 2, u + 1}).obj X).op ⟶ spaces.{u + 1})
    (hLim : PreservesSmallLimits.{u, u + 2} F)
    (hSmall : ∀ x : X _⦋0⦌,
      IsEssentiallySmallSpace.{u}
        (spaces.vertexEquiv (F.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up x)))).obj) :
    ∃ U : X _⦋0⦌,
      AreHomotopic ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} X).hom ≫ F)
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
  obtain ⟨F₀, hF₀Lim, hF₀Hom⟩ := exists_smallSpaceSheafFactorization_of_essentiallySmall F hLim hSmall
  obtain ⟨U, hU⟩ := exists_representingObject_of_isInfinityTopos hX F₀ hF₀Lim
  refine ⟨U, ?_⟩
  have h1 : AreHomotopic ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} X).hom ≫
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F₀ ≫ spacesValueUniverseLift.{u}))
      ((ToposRepresentability.uliftOpIso.{u + 1, u + 2} X).hom ≫ F) :=
    hF₀Hom.comp_left (ToposRepresentability.uliftOpIso.{u + 1, u + 2} X).hom
  have heq : (ToposRepresentability.uliftOpIso.{u + 1, u + 2} X).hom ≫
      ((SSet.uliftFunctor.{u + 2, u + 1}).map F₀ ≫ spacesValueUniverseLift.{u}) =
      (SSet.uliftFunctor.{u + 2, u + 1}).map F₀ ≫ spacesValueUniverseLift.{u} := rfl
  rw [heq] at h1
  exact h1.symm.trans hU

end

end HigherToposTheory
