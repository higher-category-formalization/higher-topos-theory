module

public import HigherToposTheory.Chapter5.IndCanonicalRepresentative
public import HigherToposTheory.Chapter5.LocallySmallYoneda
public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter6.LiteralAccessibility

import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter5.AccessibleCompactEmbedding
import HigherToposTheory.Chapter5.ColimitPreservationOnCompacts
import HigherToposTheory.Chapter5.IndObjectCharacterizations
import HigherToposTheory.Chapter5.IndYonedaColimits
import HigherToposTheory.Chapter5.KappaClosed
import HigherToposTheory.Chapter5.KappaClosedIdempotentComplete
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.AccessibleDiagramCategories
import all HigherToposTheory.Chapter5.IndFinitePosetDiagrams
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter6.SpacesUniverseEmbedding
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import all HigherToposTheory.Chapter5.PrintedYoneda

/-!
# Alternative proof of presentable representability via Ind-objects (HTT Remark 5.5.2.8)

Formalization of [HTT Remark 5.5.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=483)
(April 9, 2017, printed p. 465): adapting the Ind-object / `κ`-compact restriction proof strategy of
Proposition 5.5.2.7 to obtain a localization-free alternative proof of Proposition 5.5.2.2 for every
presentable `∞`-category `C : SSet.{u + 1}`.

## Proof architecture (independent of Theorem 5.5.1.1 and Corollary 5.5.2.4)

Unlike the printed proof of Proposition 5.5.2.2 (which presents `C` as an accessible localization
of a presheaf `∞`-category via Theorem 5.5.1.1), this module never passes through presheaf
localizations:

1. **Presentable `∞`-categories as `Ind_κ(A)` with `A` `κ`-closed**
   (`exists_isKappaClosed_indObjects_equivalence_of_isPresentable`): given a presentable
   quasicategory `C : SSet.{u + 1}`, its subcategory `C^κ` of `κ`-compact objects is `κ`-closed
   (HTT Corollary 5.3.4.15, `isKappaClosed_kappaCompactObjects`) and essentially `u`-small
   (`isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible`), so a small model
   `A : SSet.{u}` of `C^κ` satisfies `IsKappaClosed A κ` and admits a categorical equivalence
   `e : Ind_κ(A) ⟶ C`.
2. **Constructing the representing object in `Ind_κ(A)`**
   (`exists_representingObject_indObjects_of_preservesSmallLimits`): for a `u`-small-limit-preserving
   functor `G : (Ind_κ(A))ᵒᵖ ⟶ spaces.{u}`, restricting along the Yoneda embedding
   `j : A↑ ⟶ Ind_κ(A)` yields a presheaf `x ∈ P(A)` preserving `κ`-small limits (by HTT
   Proposition 5.3.5.14, `isColimitDiagram_yoneda_indObjects_of_lift`). By HTT Corollary 5.3.5.4
   (`isIndObject_iff_preservesKappaSmallLimits`), the classified right fibration `C̃_κ ⟶ A` is
   `κ`-filtered, so `x` lies in `Ind_κ(A)` (as the `κ`-filtered colimit of `C̃_κ ⟶ A ↪ Ind_κ(A)`).
3. **Uniqueness on `Ind_κ(A)` via HTT Proposition 5.3.5.10**: the functor `G' : (Ind_κ(A))ᵒᵖ ⟶ S`
   represented by `x ∈ Ind_κ(A)` (via `locallySmallYonedaEmbedding`) and `G` both preserve `u`-small
   limits (so their opposites are `κ`-continuous functors `Ind_κ(A) ⟶ Sᵒᵖ`), and their restrictions
   along `j` are homotopic by Yoneda (`areHomotopic_presheafYonedaRestriction`). Applying HTT
   Proposition 5.3.5.10 (`IndCanonicalRepresentative.categoricalEquivalences_indYonedaRestriction`)
   with target `spaces.{u}.op` concludes `G ≃ G'`.
4. **Full equivalence for every presentable `C : SSet.{u + 1}`**
   (`isRepresentable_iff_preservesSmallLimits_via_ind`,
   `isRepresentable_printedCovariant_iff_preservesSmallLimits_via_ind`): transporting along
   `e : Ind_κ(A) ≃ C` gives both directions of Proposition 5.5.2.2, in both the
   `locallySmallYonedaEmbedding` form and the `printedCovariantYonedaRestriction` form.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory.IndRepresentability

noncomputable section

private abbrev U₀ := SSet.uliftFunctor.{u + 1, u}
private abbrev V := SSet.uliftFunctor.{u + 2, u + 1}

/-! ### Section 1: Elementary opposite, ulift, and cardinal helpers -/

private def uliftOpIso (X : SSet.{v}) :
    (SSet.uliftFunctor.{v + 1, v}).obj X.op ≅ ((SSet.uliftFunctor.{v + 1, v}).obj X).op :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by intros; rfl)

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
  let _ : B.op.Quasicategory := quasicategory_op
  obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 he
  have hσ : ∀ (a : B _⦋0⦌),
      SSet.opObjEquiv.symm (SSet.Edge.id a).edge =
        (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge := by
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

private theorem isIso_homMk_of_same_edge {B : SSet.{v}} [B.Quasicategory]
    {x₁ y₁ x₂ y₂ : B _⦋0⦌} {e₁ : B.Edge x₁ y₁} (e₂ : B.Edge x₂ y₂)
    (h : IsIso (SSet.HomotopyCategory.homMk e₁)) (heq : e₁.edge = e₂.edge) :
    IsIso (SSet.HomotopyCategory.homMk e₂) := by
  have hx : x₁ = x₂ := e₁.src_eq.symm.trans ((congrArg (B.δ 1) heq).trans e₂.src_eq)
  have hy : y₁ = y₂ := e₁.tgt_eq.symm.trans ((congrArg (B.δ 0) heq).trans e₂.tgt_eq)
  subst hx; subst hy
  have : e₁ = e₂ := SSet.Edge.ext heq
  subst this
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_op {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B}
    (h : AreHomotopic f g) :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) := by
  let _ : B.op.Quasicategory := quasicategory_op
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
    have hedge : cylinderEdge H' x = SSet.opObjEquiv.symm (cylinderEdge H x₀) := by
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
    exact isIso_homMk_of_same_edge (SSet.Edge.mk' (cylinderEdge H' x)) hiso hedge.symm
  exact ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (isoClass_of_equivalenceCylinder H' hH'₀ hH'₁ hEq)).symm

private theorem areHomotopic_iff_op {A B : SSet.{v}} [B.Quasicategory] {f g : A ⟶ B} :
    AreHomotopic (SSet.opFunctor.map f) (SSet.opFunctor.map g) ↔ AreHomotopic f g := by
  refine ⟨fun h ↦ ?_, areHomotopic_op⟩
  let _ : B.op.Quasicategory := quasicategory_op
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

private theorem nonempty_vertex_iso {K X : SSet.{v}} [X.Quasicategory] {f g : K ⟶ X}
    (h : AreHomotopic f g) (k : K _⦋0⦌) :
    Nonempty (HomotopyCategory.mk (f.app (op ⦋0⦌) k) ≅ HomotopyCategory.mk (g.app (op ⦋0⦌) k)) := by
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at h
  obtain ⟨iso⟩ := h
  let ev := mapHomotopyCategory (evalAtVertex k X)
  have hf : ev.obj (HomotopyCategory.mk (X := (ihom K).obj X)
      (SSet.functionSpaceVertexEquiv K X f)) = HomotopyCategory.mk (f.app (op ⦋0⦌) k) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv f k)
  have hg : ev.obj (HomotopyCategory.mk (X := (ihom K).obj X)
      (SSet.functionSpaceVertexEquiv K X g)) = HomotopyCategory.mk (g.app (op ⦋0⦌) k) := by
    rw [SSet.mapHomotopyCategory_obj_mk]
    exact congrArg HomotopyCategory.mk (evalAtVertex_functionSpaceVertexEquiv g k)
  exact ⟨eqToIso hf.symm ≪≫ ev.mapIso iso ≪≫ eqToIso hg⟩

private theorem areHomotopic_ulift_map {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    AreHomotopic ((SSet.uliftFunctor.{w, v}).map f) ((SSet.uliftFunctor.{w, v}).map g) := by
  let L := SSet.uliftFunctor.{w, v}
  let J := SSet.coherentIso.{v}
  let _ : (L.obj B).Quasicategory := (quasicategory_ulift_iff B).2 inferInstance
  let _ : J.KanComplex := coherentIso_kanComplex
  let _ : (L.obj J).KanComplex := (kanComplex_ulift_iff J).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ f g).1 h
  have hEnd (x : J _⦋0⦌) :
      CartesianMonoidalCategory.lift (𝟙 (L.obj A)) (SSet.const (ULift.up x : (L.obj J) _⦋0⦌)) ≫
        (Functor.LaxMonoidal.μ L A J ≫ L.map H) =
      L.map (CartesianMonoidalCategory.lift (𝟙 A) (SSet.const x) ≫ H) := by
    rw [L.map_comp, ← Category.assoc]
    congr 1
    apply (cancel_mono (inv (Functor.LaxMonoidal.μ L A J))).1
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show inv (Functor.LaxMonoidal.μ L A J) ≫ fst (L.obj A) (L.obj J) =
          L.map (fst A J) by rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst],
        ← L.map_comp, CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst,
        L.map_id]
    · rw [Category.assoc, show inv (Functor.LaxMonoidal.μ L A J) ≫ snd (L.obj A) (L.obj J) =
          L.map (snd A J) by rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd],
        ← L.map_comp, CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd]
      apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl
  exact (areHomotopic_iff_exists_contractibleKanCylinder_hom
    ((isWeaklyContractible_ulift_iff J).2 coherentIso_isWeaklyContractible)
    (x := ULift.up SSet.coherentIso.x₀) (y := ULift.up SSet.coherentIso.x₁)
    (fun hxy ↦ coherentIso_x₀_ne_x₁ (congrArg ULift.down hxy)) _ _).2
    ⟨_, (hEnd _).trans (congrArg L.map h₀), (hEnd _).trans (congrArg L.map h₁)⟩

private theorem hasSmallKappaFilteredColimits_spaces_op {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    HasSmallKappaFilteredColimits.{u + 1, u, u} spaces.{u}.op κ := by
  let _ : spaces.{u}.op.Quasicategory := quasicategory_op
  refine ⟨inferInstance, hκ, fun {K} hK _ d ↦ ?_⟩
  let _ : FunctorToTypes.Small.{u} K.op := fun m ↦ hK (op m.unop)
  let d' : K.op ⟶ spaces.{u} :=
    SSet.opFunctor.map d ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom
  obtain ⟨q, hq, _, hlim⟩ := exists_limitDiagram_spaces d'
  let q' : simplicialRightCone K ⟶ spaces.{u}.op :=
    simplicialRightConeFunctor.map (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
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
  have hnat : (SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map d =
      d ≫ (SSet.opFunctorCompOpFunctorIso.app spaces.{u}.op).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality d).symm
  change ((SSet.opFunctorCompOpFunctorIso.app K).inv ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map d) ≫ _ = d
  rw [hnat, Category.assoc]
  have hcancel : (SSet.opFunctorCompOpFunctorIso.app spaces.{u}.op).inv ≫
      SSet.opFunctor.map (SSet.opFunctorCompOpFunctorIso.app spaces.{u}).hom =
      𝟙 spaces.{u}.op := by
    apply SSet.hom_ext; intro m; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [hcancel, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallColimits_op_of_preservesSmallLimits {B C : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] {f : B ⟶ C} (hf : PreservesSmallLimits.{u, v} f) :
    PresheafAmbient.PreservesSmallColimits.{u} (SSet.opFunctor.map f) := by
  intro K hK c hc
  let _ : FunctorToTypes.Small.{u} K.op := fun d' ↦ hK (op d'.unop)
  let _ : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ (𝟭 SSet.{v}).obj K) :=
    fun d' ↦ hK (op d'.unop)
  let _ : B.op.Quasicategory := quasicategory_op
  let _ : C.op.Quasicategory := quasicategory_op
  let _ : B.op.op.Quasicategory := quasicategory_op
  let _ : C.op.op.Quasicategory := quasicategory_op
  let _ : ((SSet.opFunctor ⋙ SSet.opFunctor).obj B).Quasicategory := quasicategory_op
  let _ : ((SSet.opFunctor ⋙ SSet.opFunctor).obj C).Quasicategory := quasicategory_op
  let _ : ((𝟭 SSet.{v}).obj B).Quasicategory := inferInstanceAs B.Quasicategory
  let _ : ((𝟭 SSet.{v}).obj C).Quasicategory := inferInstanceAs C.Quasicategory
  rw [isColimitDiagram_iff_isLimitDiagram_opposite] at hc ⊢
  rw [oppositeCoconeDiagram_postcomp]
  let eB := SSet.opFunctorCompOpFunctorIso.app B
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  have hnat : SSet.opFunctor.map (SSet.opFunctor.map f) ≫ eC.hom = eB.hom ≫ f :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality f
  apply (isLimitDiagram_comp_iff_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso eC.hom) _).1
  rw [Category.assoc, hnat, ← Category.assoc]
  exact hf (oppositeCoconeDiagram c ≫ eB.hom)
    ((isLimitDiagram_comp_iff_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso eB.hom) _).2 hc)

private theorem hasCardinalLT_simplices_of_N {K : SSet.{v}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) (m : SimplexCategoryᵒᵖ) :
    HasCardinalLT (K.obj m) κ := by
  let _ : Fact κ.IsRegular := ⟨hκ⟩
  rcases m with ⟨m⟩
  induction m using SimplexCategory.rec with
  | _ n =>
    refine (hasCardinalLT_sigma (fun s : K.N ↦ ⦋n⦌ ⟶ ⦋s.dim⦌) κ hK
      (fun _ ↦ hasCardinalLT_of_finite _ κ hκ.aleph0_le)).of_surjective
        (fun ⟨s, f⟩ ↦ K.map f.op s.simplex) ?_
    intro x
    obtain ⟨m', f, _, y, hy⟩ := K.exists_nonDegenerate x
    exact ⟨⟨SSet.N.mk y.1 y.2, f⟩, hy.symm⟩

private theorem small_of_hasCardinalLT_N {K : SSet.{v}} {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hK : HasCardinalLT K.N κ) : FunctorToTypes.Small.{u} K := by
  intro m
  have h := hasCardinalLT_simplices_of_N hκ hK m
  rw [HasCardinalLT] at h
  have hle : Cardinal.mk (ULift.{u} (K.obj m)) ≤ Cardinal.mk (ULift.{v} κ.out) := by
    simpa [Cardinal.mk_uLift, Cardinal.mk_out] using h.le
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hle
  exact small_of_injective (f := fun x : K.obj m ↦ (e (ULift.up x)).down)
    (fun x y hxy ↦ ULift.up.inj (e.injective (ULift.down_injective hxy)))

private theorem hasCardinalLT_op_N {K : SSet.{v}} {κ : Cardinal.{u}} (hK : HasCardinalLT K.N κ) :
    HasCardinalLT K.op.N κ := by
  refine hK.of_injective (fun s : K.op.N ↦ SSet.N.mk (SSet.opObjEquiv s.simplex) ?_) ?_
  · intro hdeg
    rw [SSet.mem_degenerate_iff] at hdeg
    obtain ⟨m, hm, f, hf, y, hy⟩ := hdeg
    have hdegOp : s.simplex ∈ K.op.degenerate s.dim := by
      rw [SSet.mem_degenerate_iff]
      let f' : ⦋s.dim⦌ ⟶ ⦋m⦌ := SimplexCategory.rev.map f
      have hf' : Epi f' := by
        have : Epi f := hf
        exact SimplexCategory.rev.map_epi f
      refine ⟨m, hm, f', hf', SSet.opObjEquiv.symm y, ?_⟩
      apply SSet.opObjEquiv.injective
      change K.map (SimplexCategory.rev.map f').op y = _
      have hrev2 : SimplexCategory.rev.map f' = f := by
        apply SimplexCategory.Hom.ext
        ext i
        change ((f i.rev.rev).rev.rev : Fin (m + 1)).val = (f i).val
        rw [Fin.rev_rev, Fin.rev_rev]
      rw [hrev2]
      exact hy
    exact s.nonDegenerate hdegOp
  · intro s₁ s₂ h
    have h' := (SSet.N.ext_iff _ _).1 h
    obtain ⟨n₁, x₁, hx₁, rfl⟩ := s₁.mk_surjective
    obtain ⟨n₂, x₂, hx₂, rfl⟩ := s₂.mk_surjective
    obtain rfl : n₁ = n₂ := SSet.S.dim_eq_of_mk_eq h'
    exact (SSet.N.ext_iff _ _).2 ((SSet.S.ext_iff _ _).2
      (SSet.opObjEquiv.injective ((SSet.S.ext_iff _ _).1 h')))

/-! ### Section 2: Presentable ∞-categories as `Ind_κ(A)` with `A` `κ`-closed -/

private theorem isKappaClosed_descend {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{u}}
    (hU : IsKappaClosed (U₀.obj A) κ) : IsKappaClosed A κ := by
  refine ⟨inferInstance, hU.isRegular, fun {K} hK p ↦ ?_⟩
  have hK' : HasCardinalLT (U₀.obj K).N κ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff.{u, u + 1} K κ).2 hK
  obtain ⟨c, hbase, hc⟩ := hU.exists_colimitDiagram hK' (U₀.map p)
  let c₀ : simplicialRightCone K ⟶ A := IndAmbient.descendCone.{u, u + 1} c
  have hLift : IndAmbient.liftCone.{u, u + 1} c₀ = c := IndAmbient.liftCone_descendCone c
  have hc₀ : IsColimitDiagram c₀ :=
    (IndAmbient.isColimitDiagram_liftCone_iff.{u, u + 1} c₀).1 (hLift.symm ▸ hc)
  have hbase₀ : simplicialRightConeDiagram.app K ≫ c₀ = p := by
    apply fullyFaithfulSSetULift.{u, u + 1}.map_injective
    have hdiag := IndAmbient.liftCone_diagram.{u, u + 1} c₀
    rw [hLift] at hdiag
    exact hdiag.symm.trans hbase
  exact ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c₀, hbase₀⟩,
    (isInfinityColimit_iff_isColimitDiagram p _).2 (by simpa [Equiv.apply_symm_apply] using hc₀)⟩

/-- Every presentable `∞`-category `C : SSet.{u + 1}` is categorically equivalent to `Ind_κ(A)`
for a small regular cardinal `κ` and a small `κ`-closed quasicategory `A : SSet.{u}`. -/
theorem exists_isKappaClosed_indObjects_equivalence_of_isPresentable
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    ∃ (κ : Cardinal.{u}) (A : SSet.{u}) (_ : A.Quasicategory),
      IsKappaClosed A κ ∧
      ∃ e : (indObjects A κ : SSet.{u + 1}) ⟶ C, categoricalEquivalences e := by
  obtain ⟨⟨_, κ, hAcc⟩, hColim⟩ := hC
  have hκ : κ.IsRegular := hAcc.1.isRegular
  have hInd : IsIndKappaAccessible.{u} C κ := isIndKappaAccessible_iff.2 hAcc
  let Cκ := kappaCompactObjects.{u + 1, u, u} C κ
  let _ : (Cκ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have hCκClosed : IsKappaClosed (Cκ : SSet.{u + 1}) κ :=
    isKappaClosed_kappaCompactObjects.{u, u + 1} hColim hκ
  have hCκSmall : IsEssentiallySmallQuasicategory.{u} (Cκ : SSet.{u + 1}) :=
    (AccessibleCompactEmbedding.isEssentiallySmallQuasicategory_kappaCompactObjects_of_isIndKappaAccessible
      hκ hInd.2).1
  obtain ⟨B, hBsmall, hBqc, fB, hfB⟩ := hCκSmall
  let _ : B.Quasicategory := hBqc
  let _ : FunctorToTypes.Small.{u} B := hBsmall
  let A : SSet.{u} := FunctorToTypes.shrink.{u} B
  let eAB : U₀.obj A ≅ B := IndAmbient.shrinkLiftIso.{u, u + 1} B
  have hAl : (U₀.obj A).Quasicategory := quasicategory_of_iso eAB.symm
  have hA : A.Quasicategory := (quasicategory_ulift_iff A).1 hAl
  have hEquivACκ : categoricalEquivalences (eAB.hom ≫ fB) :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eAB.hom) hfB
  obtain ⟨gB, hgfB, hfgB⟩ := (categoricalEquivalences_iff_exists_inverse (eAB.hom ≫ fB)).1 hEquivACκ
  have hgB : categoricalEquivalences gB :=
    (categoricalEquivalences_iff_exists_inverse gB).2 ⟨eAB.hom ≫ fB, hfgB, hgfB⟩
  have hAUClosed : IsKappaClosed (U₀.obj A) κ := hCκClosed.of_categoricalEquivalences hgB
  have hAClosed : IsKappaClosed A κ := isKappaClosed_descend hAUClosed
  -- Now construct a categorical equivalence `Ind_κ(A) ⟶ C` from the compact generating subcategory `A`.
  let j' : U₀.obj A ⟶ C := eAB.hom ≫ fB ≫ Cκ.ι
  have hj'FF : SimplicialMap.IsFullyFaithful j' := by
    have h1 : SimplicialMap.IsFullyFaithful (eAB.hom ≫ fB) :=
      ((SimplicialMap.isGeometricEquivalence_iff _).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEquivACκ)).1
    have h2 : SimplicialMap.IsFullyFaithful Cκ.ι := isFullyFaithful_fullSubcategory_ι _
    have hj'eq : j' = (eAB.hom ≫ fB) ≫ Cκ.ι := (Category.assoc eAB.hom fB Cκ.ι).symm
    rw [hj'eq]
    exact isFullyFaithful_comp h1 h2
  have hj'Comp : ∀ a : (U₀.obj A) _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} κ (j'.app (op ⦋0⦌) a) := fun a ↦
    (mem_fullSubcategory_obj_zero _ _).1 ((eAB.hom ≫ fB).app (op ⦋0⦌) a).property
  have hGen : ∀ y : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K)
      (_ : IsKappaFiltered K κ) (d : K ⟶ U₀.obj A) (q : simplicialRightCone K ⟶ C),
      simplicialRightConeDiagram.app K ≫ q = d ≫ j' ∧ IsColimitDiagram q ∧
      Nonempty (HomotopyCategory.mk (colimitConeApex q) ≅ HomotopyCategory.mk y) := by
    obtain ⟨_, B₀, _, _, f₀, _, hf₀Comp, hGen₀⟩ := hAcc
    have hfgB' : AreHomotopic (gB ≫ eAB.hom ≫ fB) (𝟙 (Cκ : SSet.{u + 1})) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfgB
    intro y
    obtain ⟨K, hKsmall, hKfilt, d₀, q₀, hbase₀, hq₀, ⟨i₀⟩⟩ := hGen₀ y
    let _ : FunctorToTypes.Small.{u} K := hKsmall
    let dCκ : K ⟶ (Cκ : SSet.{u + 1}) :=
      Subcomplex.lift (d₀ ≫ f₀) (range_le_fullSubcategory_of_vertices _ _ fun k ↦
        hf₀Comp (d₀.app (op ⦋0⦌) k))
    have hdCκ : dCκ ≫ Cκ.ι = d₀ ≫ f₀ := Subcomplex.lift_ι _ _
    let d : K ⟶ U₀.obj A := dCκ ≫ gB
    obtain ⟨q, hbase, hq⟩ := hColim (d ≫ j')
    have hBaseHom : AreHomotopic (simplicialRightConeDiagram.app K ≫ q)
        (simplicialRightConeDiagram.app K ≫ q₀) := by
      rw [hbase, hbase₀, ← hdCκ]
      have h1 : d ≫ j' = dCκ ≫ (gB ≫ eAB.hom ≫ fB) ≫ Cκ.ι := by
        dsimp only [d, j']; simp only [Category.assoc]
      rw [h1]
      simpa only [Category.id_comp] using (hfgB'.comp_right Cκ.ι).comp_left dCκ
    obtain ⟨iApex⟩ := nonempty_iso_of_homotopic_base hq hq₀ hBaseHom
    exact ⟨K, hKsmall, hKfilt, d, q, hbase, hq, ⟨iApex ≪≫ i₀⟩⟩
  let j := indYonedaEmbedding A κ hκ
  obtain ⟨e, heCont, hje⟩ := (isFreeCocompletion_indYonedaEmbedding A hκ).exists_extension
    ((admitsColimitsIndexedBy_smallFilteredShapes_iff hκ).2 hAcc.1) (g := j')
    fun _ _ h ↦ (Set.notMem_empty _ h).elim
  have heCont' : IsSmallKappaContinuous.{u + 1, u, u} e κ :=
    (preservesColimitsIndexedBy_smallFilteredShapes_iff
      (hasSmallKappaFilteredColimits_indObjects A hκ) e).1 heCont
  have heFF : SimplicialMap.IsFullyFaithful e := isFullyFaithful_of_compact_generation
    (isSmallFilteredColimitOf_indYonedaEmbedding hκ) heCont'
    (indYonedaEmbedding_isFullyFaithful A κ hκ)
    (isFullyFaithful_of_areHomotopic hje.symm hj'FF)
    (isKappaCompactObject_indYonedaEmbedding A hκ) fun a ↦ by
      obtain ⟨i⟩ := nonempty_vertex_iso hje a
      exact .of_retract (Retract.ofIso i) (hj'Comp a)
  have heEq : categoricalEquivalences e :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse e).2
      ⟨⟨fun y ↦ by
        obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
        obtain ⟨K, _, hKfilt, d, q, hbase, hq, ⟨i⟩⟩ := hGen y
        obtain ⟨t, ht, htc⟩ := heCont'.domain.exists_colimit hKfilt (d ≫ j)
        obtain ⟨i'⟩ := nonempty_iso_of_homotopic_base (heCont'.preserves_colimit hKfilt t htc) hq (by
          have h1 : simplicialRightConeDiagram.app K ≫ t ≫ e = d ≫ j ≫ e :=
            (Category.assoc _ t e).symm.trans ((congrArg (· ≫ e) ht).trans (Category.assoc _ _ _))
          exact h1 ▸ hbase ▸ hje.comp_left d)
        exact ⟨HomotopyCategory.mk (colimitConeApex t), ⟨i' ≪≫ i⟩⟩⟩,
        (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap
          e).1 heFF⟩
  exact ⟨κ, A, hA, hAClosed, e, heEq⟩

/-! ### Section 3: Representability predicates and Yoneda comparison -/

/-- The functor `Dᵒᵖ ⟶ spaces.{u}` represented by a vertex `U : D _⦋0⦌`, obtained by evaluating
the locally small Yoneda embedding at `U`. -/
@[expose] def locallySmallRepresentedFunctor {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (U : D _⦋0⦌) :
    D.op ⟶ spaces.{u} :=
  (SSet.functionSpaceVertexEquiv D.op spaces.{u}).symm
    ((locallySmallYonedaEmbedding D hD).app (op ⦋0⦌) U)

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `presheavesValueLift D` at a vertex `f : Dᵒᵖ ⟶ spaces.{u}` gives
`V.map f ≫ spacesValueUniverseLift`. -/
private theorem presheavesValueLift_eval_vertex (D : SSet.{u + 1}) (f : D.op ⟶ spaces.{u}) :
    (SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
      ((presheavesValueLift D).app (op ⦋0⦌) (ULift.up (SSet.functionSpaceVertexEquiv _ _ f))) =
      V.map f ≫ spacesValueUniverseLift.{u} := by
  let v₀ : (V.obj ((ihom D.op).obj spaces.{u})) _⦋0⦌ :=
    ULift.up (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)
  apply (SSet.functionSpaceVertexEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  apply SSet.yonedaEquiv.symm.injective
  have h1 : SSet.yonedaEquiv.symm ((presheavesValueLift D).app (op ⦋0⦌) v₀) =
      SSet.const v₀ ≫ presheavesValueLift D := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [h1]
  apply uncurry_injective
  have hcur : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}
      (V.map f ≫ spacesValueUniverseLift.{u})) =
      curry (fst (V.obj D.op) Δ[0] ≫ V.map f ≫ spacesValueUniverseLift.{u}) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [hcur, uncurry_curry]
  change (V.obj D.op ◁ SSet.const v₀) ≫ uncurry (presheavesValueLift D) = _
  unfold presheavesValueLift
  rw [uncurry_natural_right, simplicialULiftExpComparison, uncurry_curry]
  have hconst : ((V.obj D.op ◁ SSet.const v₀) ≫
      Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u})) ≫
      V.map ((ihom.ev D.op).app spaces.{u}) = fst (V.obj D.op) Δ[0] ≫ V.map f := by
    let ePt : (Δ[0] : SSet.{u + 2}) ≅ V.obj (Δ[0] : SSet.{u + 1}) :=
      { hom := SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))
        inv := stdSimplex.isTerminalObj₀.from _
        hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
          apply ULift.ext; exact stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm) }
    have hL : (V.obj D.op ◁ SSet.const v₀) ≫
        Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u}) =
        (V.obj D.op ◁ ePt.hom) ≫ Functor.LaxMonoidal.μ V D.op Δ[0] ≫
          V.map (D.op ◁ SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) := by
      apply (cancel_mono (inv (Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u})))).1
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc,
          show inv (Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u})) ≫
            fst (V.obj D.op) (V.obj ((ihom D.op).obj spaces.{u})) =
            V.map (fst D.op ((ihom D.op).obj spaces.{u})) by
              rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst],
          ← V.map_comp, CartesianMonoidalCategory.whiskerLeft_fst, Functor.Monoidal.μ_fst]
      · have hSnd : inv (Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u})) ≫
            snd (V.obj D.op) (V.obj ((ihom D.op).obj spaces.{u})) =
            V.map (snd D.op ((ihom D.op).obj spaces.{u})) := by
          rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd]
        calc (V.obj D.op ◁ SSet.const v₀) ≫ snd (V.obj D.op) (V.obj ((ihom D.op).obj spaces.{u}))
            = snd (V.obj D.op) Δ[0] ≫ SSet.const v₀ :=
              CartesianMonoidalCategory.whiskerLeft_snd _ _
          _ = snd (V.obj D.op) Δ[0] ≫ ePt.hom ≫
                V.map (SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) := by
              refine congrArg (snd (V.obj D.op) Δ[0] ≫ ·) ?_
              change SSet.const v₀ = SSet.const _ ≫ _
              rw [SSet.const_comp]
              rfl
          _ = (V.obj D.op ◁ ePt.hom) ≫ snd (V.obj D.op) (V.obj Δ[0]) ≫
                V.map (SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) := by
              rw [← Category.assoc, ← CartesianMonoidalCategory.whiskerLeft_snd, Category.assoc]
          _ = (V.obj D.op ◁ ePt.hom) ≫ Functor.LaxMonoidal.μ V D.op Δ[0] ≫
                V.map (snd D.op Δ[0] ≫ SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) := by
              rw [V.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ V D.op Δ[0]),
                Functor.Monoidal.μ_snd]
          _ = (V.obj D.op ◁ ePt.hom) ≫ Functor.LaxMonoidal.μ V D.op Δ[0] ≫
                V.map ((D.op ◁ SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) ≫
                  snd D.op ((ihom D.op).obj spaces.{u})) := by
              rw [CartesianMonoidalCategory.whiskerLeft_snd]
          _ = ((V.obj D.op ◁ ePt.hom) ≫ Functor.LaxMonoidal.μ V D.op Δ[0] ≫
                V.map (D.op ◁ SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f))) ≫
                inv (Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u})) ≫
                snd (V.obj D.op) (V.obj ((ihom D.op).obj spaces.{u})) := by
              rw [hSnd, V.map_comp, Category.assoc, Category.assoc]
    rw [hL, Category.assoc, Category.assoc, ← V.map_comp]
    have hev : (D.op ◁ SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f)) ≫
        (ihom.ev D.op).app spaces.{u} = fst D.op Δ[0] ≫ f := by
      have hcurf : SSet.const (SSet.functionSpaceVertexEquiv D.op spaces.{u} f) =
          curry (fst D.op Δ[0] ≫ f) := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        rfl
      rw [hcurf, ← uncurry_eq, uncurry_curry]
    rw [hev, V.map_comp, ← Category.assoc (Functor.LaxMonoidal.μ V D.op Δ[0]),
      Functor.Monoidal.μ_fst, ← Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst]
  have hFinal : (V.obj D.op ◁ SSet.const v₀) ≫
      (Functor.LaxMonoidal.μ V D.op ((ihom D.op).obj spaces.{u}) ≫
        V.map ((ihom.ev D.op).app spaces.{u})) ≫ spacesValueUniverseLift.{u} =
      fst (V.obj D.op) Δ[0] ≫ V.map f ≫ spacesValueUniverseLift.{u} := by
    rw [← Category.assoc, ← Category.assoc, hconst, Category.assoc]
  exact hFinal

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `printedYonedaEmbedding D` at `U : D _⦋0⦌` agrees up to homotopy with
`printedCovariantYonedaRestriction (opObjEquiv.symm U)`. -/
private theorem areHomotopic_printedYonedaEmbedding_eval_printedCovariant
    {D : SSet.{u + 1}} [D.Quasicategory] (U : D _⦋0⦌) :
    AreHomotopic
      ((SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
        ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up U)))
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
  let _ : D.op.Quasicategory := quasicategory_op
  let _ : D.op.op.Quasicategory := quasicategory_op
  let eD : D ⟶ D.op.op := (SSet.opFunctorCompOpFunctorIso.app D).inv
  have heFF : SimplicialMap.IsFullyFaithful eD :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eD)).1
  have hNat := areHomotopic_printedYonedaEmbedding_of_isFullyFaithful heFF
  have hVert : Nonempty (HomotopyCategory.mk ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up U)) ≅
      HomotopyCategory.mk ((V.map eD ≫ printedYonedaEmbedding D.op.op ≫
        (pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1}).app (op ⦋0⦌) (ULift.up U))) :=
    nonempty_vertex_iso hNat (ULift.up U)
  have hHom : AreHomotopic
      ((SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
        ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up U)))
      ((SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
        ((V.map eD ≫ printedYonedaEmbedding D.op.op ≫
          (pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1}).app (op ⦋0⦌) (ULift.up U))) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hVert
  have hEq : (SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
      ((V.map eD ≫ printedYonedaEmbedding D.op.op ≫
        (pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1}).app (op ⦋0⦌) (ULift.up U)) =
      printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U) := by
    apply (SSet.functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    let u₀ : (V.obj D.op.op) _⦋0⦌ := ULift.up (eD.app (op ⦋0⦌) U)
    have hLHS : SSet.yonedaEquiv.symm ((V.map eD ≫ printedYonedaEmbedding D.op.op ≫
        (pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1}).app (op ⦋0⦌) (ULift.up U)) =
        SSet.const u₀ ≫ printedYonedaEmbedding D.op.op ≫
          (pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1} := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      rfl
    have hRHS : SSet.yonedaEquiv.symm (SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U))) =
        curry (fst (V.obj D.op) Δ[0] ≫ printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hLHS, hRHS, uncurry_curry]
    rw [← Category.assoc]
    change (V.obj D.op ◁ (SSet.const u₀ ≫ printedYonedaEmbedding D.op.op)) ≫
      uncurry ((pre (V.map (SSet.opFunctor.map eD))).app spaces.{u + 1}) = _
    rw [uncurry_pre, whiskerLeft_comp_assoc]
    have hcomm : (V.obj D.op ◁ SSet.const u₀) ≫
        (V.obj D.op ◁ printedYonedaEmbedding D.op.op) ≫
        (V.map (SSet.opFunctor.map eD) ▷ (ihom (V.obj D.op.op.op)).obj spaces.{u + 1}) ≫
        (ihom.ev (V.obj D.op.op.op)).app spaces.{u + 1} =
        ((V.map (SSet.opFunctor.map eD) ▷ Δ[0]) ≫ (V.obj D.op.op.op ◁ SSet.const u₀)) ≫
          uncurry (printedYonedaEmbedding D.op.op) := by
      rw [uncurry_eq]
      have h1 : (V.obj D.op ◁ printedYonedaEmbedding D.op.op) ≫
          (V.map (SSet.opFunctor.map eD) ▷ (ihom (V.obj D.op.op.op)).obj spaces.{u + 1}) =
          (V.map (SSet.opFunctor.map eD) ▷ V.obj D.op.op) ≫
          (V.obj D.op.op.op ◁ printedYonedaEmbedding D.op.op) :=
        MonoidalCategory.whisker_exchange _ _
      have h2 : (V.obj D.op ◁ SSet.const u₀) ≫
          (V.map (SSet.opFunctor.map eD) ▷ V.obj D.op.op) =
          (V.map (SSet.opFunctor.map eD) ▷ Δ[0]) ≫ (V.obj D.op.op.op ◁ SSet.const u₀) :=
        MonoidalCategory.whisker_exchange _ _
      rw [← Category.assoc (V.obj D.op ◁ printedYonedaEmbedding D.op.op), h1,
        ← Category.assoc, ← Category.assoc, h2, Category.assoc, Category.assoc]
    rw [hcomm]
    unfold printedYonedaEmbedding printedCovariantYonedaRestriction
    rw [uncurry_curry]
    have hFactor : ((V.map (SSet.opFunctor.map eD) ▷ Δ[0]) ≫ (V.obj D.op.op.op ◁ SSet.const u₀)) ≫
        Functor.LaxMonoidal.μ V D.op.op.op D.op.op =
        fst (V.obj D.op) Δ[0] ≫ V.map (lift (SSet.opFunctorCompOpFunctorIso.app D.op).inv
          (SSet.const (SSet.opObjEquiv.symm (SSet.opObjEquiv.symm U) : D.op.op _⦋0⦌))) := by
      apply (cancel_mono (inv (Functor.LaxMonoidal.μ V D.op.op.op D.op.op))).1
      rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      apply CartesianMonoidalCategory.hom_ext
      · simp only [Category.assoc,
          show inv (Functor.LaxMonoidal.μ V D.op.op.op D.op.op) ≫
            fst (V.obj D.op.op.op) (V.obj D.op.op) = V.map (fst D.op.op.op D.op.op) by
              rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_fst],
          ← V.map_comp, CartesianMonoidalCategory.lift_fst]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
      · simp only [Category.assoc,
          show inv (Functor.LaxMonoidal.μ V D.op.op.op D.op.op) ≫
            snd (V.obj D.op.op.op) (V.obj D.op.op) = V.map (snd D.op.op.op D.op.op) by
              rw [IsIso.inv_comp_eq, Functor.Monoidal.μ_snd],
          ← V.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
    rw [← Category.assoc, hFactor, Category.assoc]
  exact hEq ▸ hHom

/-- Lifting `locallySmallRepresentedFunctor hD U` via `spacesValueUniverseLift` agrees up to
homotopy with `printedCovariantYonedaRestriction (opObjEquiv.symm U)`. -/
theorem areHomotopic_locallySmallRepresentedFunctor_printedCovariant
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (U : D _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 2, u + 1}).map (locallySmallRepresentedFunctor hD U) ≫
        spacesValueUniverseLift.{u})
      (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U)) := by
  have hLoc := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D hD
  have hVert := nonempty_vertex_iso hLoc (ULift.up U)
  have h1 : AreHomotopic
      ((SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
        ((V.map (locallySmallYonedaEmbedding D hD) ≫ presheavesValueLift D).app (op ⦋0⦌)
          (ULift.up U)))
      ((SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
        ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up U))) := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact hVert
  have hEq : (SSet.functionSpaceVertexEquiv (V.obj D.op) spaces.{u + 1}).symm
      ((V.map (locallySmallYonedaEmbedding D hD) ≫ presheavesValueLift D).app (op ⦋0⦌)
        (ULift.up U)) =
      V.map (locallySmallRepresentedFunctor hD U) ≫ spacesValueUniverseLift.{u} := by
    have hApp : (V.map (locallySmallYonedaEmbedding D hD) ≫ presheavesValueLift D).app (op ⦋0⦌)
        (ULift.up U) =
        (presheavesValueLift D).app (op ⦋0⦌)
          (ULift.up (SSet.functionSpaceVertexEquiv D.op spaces.{u}
            (locallySmallRepresentedFunctor hD U))) := by
      unfold locallySmallRepresentedFunctor
      rw [Equiv.apply_symm_apply]
      rfl
    rw [hApp]
    exact presheavesValueLift_eval_vertex D (locallySmallRepresentedFunctor hD U)
  exact (hEq ▸ h1).trans (areHomotopic_printedYonedaEmbedding_eval_printedCovariant U)

/-- Every locally small representable functor `Dᵒᵖ ⟶ spaces.{u}` preserves all `u`-small limits. -/
theorem preservesSmallLimits_locallySmallRepresentedFunctor
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : IsLocallySmallQuasicategory.{u, u + 1} D) (U : D _⦋0⦌) :
    PreservesSmallLimits.{u, u + 1} (locallySmallRepresentedFunctor hD U) := by
  let _ : D.op.Quasicategory := quasicategory_op
  let _ : (V.obj D.op).Quasicategory := (quasicategory_ulift_iff D.op).2 inferInstance
  have hRep := areHomotopic_locallySmallRepresentedFunctor_printedCovariant hD U
  have hPres : LargeUniverseToposSheaves.PreservesSmallLimits.{u, u + 2}
      (V.map (locallySmallRepresentedFunctor hD U) ≫ spacesValueUniverseLift.{u}) :=
    LargeUniverseToposSheaves.preservesSmallLimits_of_areHomotopic hRep.symm
      (preservesSmallLimits_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U))
  intro K hK q hq
  refine (isLimitDiagram_spacesValueUniverseLift_iff (q ≫ locallySmallRepresentedFunctor hD U)).1 ?_
  have hLiftCone : liftLeftCone (q ≫ locallySmallRepresentedFunctor hD U) ≫
      spacesValueUniverseLift.{u} =
      liftLeftCone q ≫ (V.map (locallySmallRepresentedFunctor hD U) ≫
        spacesValueUniverseLift.{u}) := by
    unfold liftLeftCone
    simp only [Category.assoc, Functor.map_comp]
  have _ : FunctorToTypes.Small.{u} (V.obj K) := fun m ↦
    small_of_injective (ULift.down_injective : Function.Injective (ULift.down : (V.obj K).obj m → K.obj m))
  exact hLiftCone.symm ▸ hPres (liftLeftCone q) ((isLimitDiagram_liftLeftCone_iff q).2 hq)

/-! ### Section 4: The Ind-object representability theorem (HTT Remark 5.5.2.8) -/

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 5.5.2.8 (core Ind-object representability step).** For a small `κ`-closed
quasicategory `A : SSet.{u}`, every `u`-small-limit-preserving functor
`G : (Ind_κ(A))ᵒᵖ ⟶ spaces.{u}` is represented by an object `xInd ∈ Ind_κ(A)` — namely the
restriction of `G` to `A` (which lies in `Ind_κ(A)` by HTT Corollary 5.3.5.4). -/
theorem exists_representingObject_indObjects_of_preservesSmallLimits
    {A : SSet.{u}} {κ : Cardinal.{u}} (hA : IsKappaClosed A κ)
    (hlocInd : IsLocallySmallQuasicategory.{u, u + 1} (indObjects A κ : SSet.{u + 1}))
    (G : (indObjects A κ : SSet.{u + 1}).op ⟶ spaces.{u})
    (hG : PreservesSmallLimits.{u, u + 1} G) :
    ∃ xInd : (indObjects A κ : SSet.{u + 1}) _⦋0⦌,
      AreHomotopic G (locallySmallRepresentedFunctor hlocInd xInd) := by
  let _ : A.Quasicategory := hA.quasicategory
  let _ : A.op.Quasicategory := quasicategory_op
  let _ : (U₀.obj A).Quasicategory := (quasicategory_ulift_iff A).2 inferInstance
  let _ : (U₀.obj A).op.Quasicategory := quasicategory_op
  let _ : (U₀.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let _ : (printedPresheaves A).Quasicategory := functorSimplicialSet_quasicategory _ _
  let I : SSet.{u + 1} := (indObjects A κ : SSet.{u + 1})
  let _ : I.Quasicategory := fullSubcategory_quasicategory _
  let _ : I.op.Quasicategory := quasicategory_op
  let _ : I.op.op.Quasicategory := quasicategory_op
  let _ : ((SSet.opFunctor ⋙ SSet.opFunctor).obj I).Quasicategory := quasicategory_op
  let _ : (U₀.obj A).op.op.Quasicategory := quasicategory_op
  let _ : ((SSet.opFunctor ⋙ SSet.opFunctor).obj (U₀.obj A)).Quasicategory := quasicategory_op
  let _ : ((𝟭 SSet.{u + 1}).obj I).Quasicategory := inferInstanceAs I.Quasicategory
  let _ : ((𝟭 SSet.{u + 1}).obj (U₀.obj A)).Quasicategory := inferInstanceAs (U₀.obj A).Quasicategory
  let _ : spaces.{u}.op.Quasicategory := quasicategory_op
  have hκ : κ.IsRegular := hA.isRegular
  let j : U₀.obj A ⟶ I := indYonedaEmbedding A κ hκ
  have hjι : j ≫ (indObjects A κ).ι = printedYonedaEmbedding A := indYonedaEmbedding_ι A κ hκ
  -- Step 1: Restrict `G` along `jᵒᵖ` to obtain a presheaf `x ∈ P(A)` and show `x ∈ Ind_κ(A)`.
  let g : U₀.obj A.op ⟶ spaces.{u} := (uliftOpIso A).hom ≫ SSet.opFunctor.map j ≫ G
  let x : (printedPresheaves A) _⦋0⦌ := SSet.functionSpaceVertexEquiv (U₀.obj A.op) spaces.{u} g
  have hxMap : printedPresheafMap A x = g := Equiv.symm_apply_apply _ g
  have hxInd : IsIndObject A κ x := by
    rw [isIndObject_iff_preservesKappaSmallLimits hA x]
    intro K hK q hq
    rw [hxMap]
    let _ : FunctorToTypes.Small.{u} K := small_of_hasCardinalLT_N hκ hK
    have hKOp : HasCardinalLT K.op.N κ := hasCardinalLT_op_N hK
    -- Opposite cone in `U₀.obj A` is a `κ`-small colimit cone, preserved by `j` (HTT Prop. 5.3.5.14).
    have hqJ : IsLimitDiagram (q ≫ (uliftOpIso A).hom ≫ SSet.opFunctor.map j) := by
      let q' : simplicialLeftCone K ⟶ (U₀.obj A).op := q ≫ (uliftOpIso A).hom
      have hq' : IsLimitDiagram q' :=
        (isLimitDiagram_comp_iff_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso (uliftOpIso A).hom) q).2 hq
      have hCol : IsColimitDiagram (oppositeLimitConeDiagram q') :=
        (isLimitDiagram_iff_isColimitDiagram_opposite q').1 hq'
      have hColA : IsColimitDiagram
          (oppositeLimitConeDiagram q' ≫ (SSet.opFunctorCompOpFunctorIso.app (U₀.obj A)).hom) :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso (SSet.opFunctorCompOpFunctorIso.app (U₀.obj A)).hom)
          _).2 hCol
      have hColJ : IsColimitDiagram
          ((oppositeLimitConeDiagram q' ≫ (SSet.opFunctorCompOpFunctorIso.app (U₀.obj A)).hom) ≫ j) :=
        isColimitDiagram_yoneda_indObjects_of_lift hκ hjι hKOp hColA
      have hNat : (SSet.opFunctorCompOpFunctorIso.app (U₀.obj A)).hom ≫ j =
          SSet.opFunctor.map (SSet.opFunctor.map j) ≫ (SSet.opFunctorCompOpFunctorIso.app I).hom :=
        (SSet.opFunctorCompOpFunctorIso.hom.naturality j).symm
      have hColJ2 : IsColimitDiagram
          ((oppositeLimitConeDiagram q' ≫ SSet.opFunctor.map (SSet.opFunctor.map j)) ≫
            (SSet.opFunctorCompOpFunctorIso.app I).hom) := by
        simpa only [Category.assoc, hNat] using hColJ
      have hColJ' : IsColimitDiagram
          (oppositeLimitConeDiagram q' ≫ SSet.opFunctor.map (SSet.opFunctor.map j)) :=
        (isColimitDiagram_comp_iff_of_categoricalEquivalences
          (SSet.categoricalEquivalences.of_isIso (SSet.opFunctorCompOpFunctorIso.app I).hom)
          _).1 hColJ2
      have hComp : oppositeLimitConeDiagram (q' ≫ SSet.opFunctor.map j) =
          oppositeLimitConeDiagram q' ≫ SSet.opFunctor.map (SSet.opFunctor.map j) := by
        unfold oppositeLimitConeDiagram
        rw [SSet.opFunctor.map_comp, Category.assoc]
      have hEq : q ≫ (uliftOpIso A).hom ≫ SSet.opFunctor.map j = q' ≫ SSet.opFunctor.map j :=
        (Category.assoc _ _ _).symm
      rw [hEq]
      exact (isLimitDiagram_iff_isColimitDiagram_opposite (q' ≫ SSet.opFunctor.map j)).2
        (hComp.symm ▸ hColJ')
    have hEqG : q ≫ g = (q ≫ (uliftOpIso A).hom ≫ SSet.opFunctor.map j) ≫ G := by
      dsimp only [g]; simp only [Category.assoc]
    rw [hEqG]
    exact hG (q ≫ (uliftOpIso A).hom ≫ SSet.opFunctor.map j) hqJ
  let xInd : I _⦋0⦌ := ⟨x, (mem_indObjects_obj_zero A κ x).2 hxInd⟩
  let G' : I.op ⟶ spaces.{u} := locallySmallRepresentedFunctor hlocInd xInd
  -- Step 2: Compare `G` and `G'` on `A` using `areHomotopic_presheafYonedaRestriction`.
  have hRestrG : AreHomotopic (SSet.opFunctor.map j ≫ G') (SSet.opFunctor.map j ≫ G) := by
    have hLoc := isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding I hlocInd
    have hFFι : SimplicialMap.IsFullyFaithful (indObjects A κ).ι := isFullyFaithful_fullSubcategory_ι _
    have hNatι := areHomotopic_printedYonedaEmbedding_of_isFullyFaithful hFFι
    have hPRes := areHomotopic_presheafYonedaRestriction A
    have hPreComp :
        (pre (V.map (SSet.opFunctor.map (indObjects A κ).ι))).app spaces.{u + 1} ≫
          (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1} =
          (pre (V.map (SSet.opFunctor.map (printedYonedaEmbedding A)))).app spaces.{u + 1} := by
      rw [← hjι, SSet.opFunctor.map_comp, V.map_comp]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre, uncurry_pre,
        MonoidalCategory.whisker_exchange_assoc, ← uncurry_eq, uncurry_pre,
        ← Category.assoc, ← MonoidalCategory.comp_whiskerRight]
    have hChain : AreHomotopic
        (V.map (locallySmallYonedaEmbedding I hlocInd) ≫ presheavesValueLift I ≫
          (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1})
        (V.map (indObjects A κ).ι ≫ presheavesValueLift (U₀.obj A)) := by
      have h1 : AreHomotopic
          (V.map (locallySmallYonedaEmbedding I hlocInd) ≫ presheavesValueLift I ≫
            (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1})
          (printedYonedaEmbedding I ≫ (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1}) := by
        have := hLoc.comp_right ((pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1})
        simpa only [Category.assoc] using this
      have h2 : AreHomotopic
          (printedYonedaEmbedding I ≫ (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1})
          (V.map (indObjects A κ).ι ≫ printedYonedaEmbedding (printedPresheaves A) ≫
            (pre (V.map (SSet.opFunctor.map (printedYonedaEmbedding A)))).app spaces.{u + 1}) := by
        have := hNatι.comp_right ((pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1})
        simpa only [Category.assoc, hPreComp] using this
      have h3 : AreHomotopic
          (V.map (indObjects A κ).ι ≫ printedYonedaEmbedding (printedPresheaves A) ≫
            (pre (V.map (SSet.opFunctor.map (printedYonedaEmbedding A)))).app spaces.{u + 1})
          (V.map (indObjects A κ).ι ≫ presheavesValueLift (U₀.obj A)) :=
        hPRes.comp_left (V.map (indObjects A κ).ι)
      exact h1.trans (h2.trans h3)
    have hCommL : presheavesValueLift I ≫ (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1} =
        V.map ((pre (SSet.opFunctor.map j)).app spaces.{u}) ≫ presheavesValueLift (U₀.obj A) := by
      unfold presheavesValueLift
      have hNatPre : (ihom (V.obj I.op)).map spacesValueUniverseLift.{u} ≫
          (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1} =
          (pre (V.map (SSet.opFunctor.map j))).app (V.obj spaces.{u}) ≫
            (ihom (V.obj (U₀.obj A).op)).map spacesValueUniverseLift.{u} :=
        ((pre (V.map (SSet.opFunctor.map j))).naturality spacesValueUniverseLift.{u}).symm
      rw [Category.assoc, hNatPre, ← Category.assoc, ← Category.assoc]
      congr 1
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_pre, uncurry_natural_left,
        simplicialULiftExpComparison, simplicialULiftExpComparison, uncurry_curry]
      have h1 : (V.obj (U₀.obj A).op ◁
          curry (Functor.LaxMonoidal.μ V I.op ((ihom I.op).obj spaces.{u}) ≫
            V.map ((ihom.ev I.op).app spaces.{u}))) ≫
          (V.map (SSet.opFunctor.map j) ▷ (ihom (V.obj I.op)).obj (V.obj spaces.{u})) ≫
          (ihom.ev (V.obj I.op)).app (V.obj spaces.{u}) =
          (V.map (SSet.opFunctor.map j) ▷ V.obj ((ihom I.op).obj spaces.{u})) ≫
          Functor.LaxMonoidal.μ V I.op ((ihom I.op).obj spaces.{u}) ≫
          V.map ((ihom.ev I.op).app spaces.{u}) := by
        have hEx : (V.obj (U₀.obj A).op ◁
            curry (Functor.LaxMonoidal.μ V I.op ((ihom I.op).obj spaces.{u}) ≫
              V.map ((ihom.ev I.op).app spaces.{u}))) ≫
            (V.map (SSet.opFunctor.map j) ▷ (ihom (V.obj I.op)).obj (V.obj spaces.{u})) =
            (V.map (SSet.opFunctor.map j) ▷ V.obj ((ihom I.op).obj spaces.{u})) ≫
            (V.obj I.op ◁ curry (Functor.LaxMonoidal.μ V I.op ((ihom I.op).obj spaces.{u}) ≫
              V.map ((ihom.ev I.op).app spaces.{u}))) :=
          MonoidalCategory.whisker_exchange _ _
        rw [← Category.assoc, hEx, Category.assoc]
        congr 1
        exact (uncurry_eq _).symm.trans (uncurry_curry _)
      rw [h1, Functor.LaxMonoidal.μ_natural_left_assoc, ← V.map_comp]
      rw [Functor.LaxMonoidal.μ_natural_right_assoc, ← V.map_comp]
      exact congrArg (Functor.LaxMonoidal.μ V (U₀.obj A).op ((ihom I.op).obj spaces.{u}) ≫ V.map ·)
        (uncurry_pre (SSet.opFunctor.map j) spaces.{u}).symm
    have hPreLift : AreHomotopic
        (V.map (locallySmallYonedaEmbedding I hlocInd ≫ (pre (SSet.opFunctor.map j)).app spaces.{u}) ≫
          presheavesValueLift (U₀.obj A))
        (V.map ((indObjects A κ).ι ≫ (pre (uliftOpIso A).inv).app spaces.{u}) ≫
          presheavesValueLift (U₀.obj A)) := by
      have hLHS : V.map (locallySmallYonedaEmbedding I hlocInd ≫
          (pre (SSet.opFunctor.map j)).app spaces.{u}) ≫ presheavesValueLift (U₀.obj A) =
          V.map (locallySmallYonedaEmbedding I hlocInd) ≫ presheavesValueLift I ≫
            (pre (V.map (SSet.opFunctor.map j))).app spaces.{u + 1} := by
        rw [V.map_comp, Category.assoc, ← hCommL]
      have hRHS : V.map ((indObjects A κ).ι ≫ (pre (uliftOpIso A).inv).app spaces.{u}) ≫
          presheavesValueLift (U₀.obj A) =
          V.map (indObjects A κ).ι ≫ presheavesValueLift (U₀.obj A) := by
        have hinv : (uliftOpIso A).inv = 𝟙 _ := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s; rfl
        have hPreId : (pre (uliftOpIso A).inv).app spaces.{u} = 𝟙 _ := by
          apply uncurry_injective
          rw [uncurry_pre, hinv, MonoidalCategory.id_whiskerRight, Category.id_comp]
          exact (uncurry_id_eq_ev _ _).symm
        rw [hPreId, Category.comp_id]
      rw [hLHS, hRHS]
      exact hChain
    have hMapHom : AreHomotopic
        (locallySmallYonedaEmbedding I hlocInd ≫ (pre (SSet.opFunctor.map j)).app spaces.{u})
        ((indObjects A κ).ι ≫ (pre (uliftOpIso A).inv).app spaces.{u}) :=
      areHomotopic_of_uliftFunctor_map (areHomotopic_of_comp_presheavesValueLift (U₀.obj A) hPreLift)
    have hVert := nonempty_vertex_iso hMapHom xInd
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    have hL : ((locallySmallYonedaEmbedding I hlocInd ≫
        (pre (SSet.opFunctor.map j)).app spaces.{u}).app (op ⦋0⦌) xInd) =
        SSet.functionSpaceVertexEquiv (U₀.obj A).op spaces.{u} (SSet.opFunctor.map j ≫ G') := by
      change ((pre (SSet.opFunctor.map j)).app spaces.{u}).app (op ⦋0⦌)
        ((locallySmallYonedaEmbedding I hlocInd).app (op ⦋0⦌) xInd) = _
      have hG'eq : (locallySmallYonedaEmbedding I hlocInd).app (op ⦋0⦌) xInd =
          SSet.functionSpaceVertexEquiv I.op spaces.{u} G' := (Equiv.apply_symm_apply _ _).symm
      rw [hG'eq]
      exact functionSpaceVertexEquiv_pre (SSet.opFunctor.map j) G'
    have hR : (((indObjects A κ).ι ≫ (pre (uliftOpIso A).inv).app spaces.{u}).app (op ⦋0⦌) xInd) =
        SSet.functionSpaceVertexEquiv (U₀.obj A).op spaces.{u} (SSet.opFunctor.map j ≫ G) := by
      change ((pre (uliftOpIso A).inv).app spaces.{u}).app (op ⦋0⦌) x = _
      have hxEq : x = SSet.functionSpaceVertexEquiv (U₀.obj A.op) spaces.{u} g := rfl
      rw [hxEq, functionSpaceVertexEquiv_pre]
      exact congrArg (SSet.functionSpaceVertexEquiv (U₀.obj A).op spaces.{u})
        ((Category.assoc _ _ _).symm.trans (by rw [Iso.inv_hom_id, Category.id_comp]))
    rwa [← hL, ← hR]
  -- Step 3: Apply HTT Proposition 5.3.5.10 on `Ind_κ(A) ⟶ spaces.{u}.op` to deduce `G ≃ G'`.
  let eI : I ≅ I.op.op := (SSet.opFunctorCompOpFunctorIso.app I).symm
  let H₁ : I ⟶ spaces.{u}.op := eI.hom ≫ SSet.opFunctor.map G
  let H₂ : I ⟶ spaces.{u}.op := eI.hom ≫ SSet.opFunctor.map G'
  have hG'Lim : PreservesSmallLimits.{u, u + 1} G' :=
    preservesSmallLimits_locallySmallRepresentedFunctor hlocInd xInd
  have hH₁Cont : PreservesColimitsIndexedBy
      (IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ) H₁ := by
    intro K hK q hq
    let _ : FunctorToTypes.Small.{u} K := hK.1
    have hEq : q ≫ H₁ = (q ≫ eI.hom) ≫ SSet.opFunctor.map G := (Category.assoc _ _ _).symm
    rw [hEq]
    exact preservesSmallColimits_op_of_preservesSmallLimits hG (q ≫ eI.hom)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eI.hom) q).2 hq)
  have hH₂Cont : PreservesColimitsIndexedBy
      (IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ) H₂ := by
    intro K hK q hq
    let _ : FunctorToTypes.Small.{u} K := hK.1
    have hEq : q ≫ H₂ = (q ≫ eI.hom) ≫ SSet.opFunctor.map G' := (Category.assoc _ _ _).symm
    rw [hEq]
    exact preservesSmallColimits_op_of_preservesSmallLimits hG'Lim (q ≫ eI.hom)
      ((isColimitDiagram_comp_iff_of_categoricalEquivalences
        (SSet.categoricalEquivalences.of_isIso eI.hom) q).2 hq)
  have hjH : AreHomotopic (j ≫ H₂) (j ≫ H₁) := by
    have hOp := areHomotopic_op hRestrG
    let eA : U₀.obj A ≅ (U₀.obj A).op.op := (SSet.opFunctorCompOpFunctorIso.app (U₀.obj A)).symm
    have hNatJ : j ≫ eI.hom = eA.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map j) :=
      SSet.opFunctorCompOpFunctorIso.inv.naturality j
    have hL : j ≫ H₂ = eA.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map j ≫ G') := by
      dsimp only [H₂]; rw [← Category.assoc, hNatJ, Category.assoc, SSet.opFunctor.map_comp]
    have hR : j ≫ H₁ = eA.hom ≫ SSet.opFunctor.map (SSet.opFunctor.map j ≫ G) := by
      dsimp only [H₁]; rw [← Category.assoc, hNatJ, Category.assoc, SSet.opFunctor.map_comp]
    rw [hL, hR]
    exact hOp.comp_left eA.hom
  have hEquiv53510 := IndCanonicalRepresentative.categoricalEquivalences_indYonedaRestriction A hκ
    (hasSmallKappaFilteredColimits_spaces_op hκ)
  let Csub := functorsPreservingColimits
    (IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ) I spaces.{u}.op
  let _ : (Csub : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  let v₁ : (Csub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv I spaces.{u}.op H₁,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change PreservesColimitsIndexedBy
          (IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ)
          ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.functionSpaceVertexEquiv _ _ H₁))
        rwa [Equiv.symm_apply_apply])⟩
  let v₂ : (Csub : SSet.{u + 1}) _⦋0⦌ :=
    ⟨SSet.functionSpaceVertexEquiv I spaces.{u}.op H₂,
      (mem_fullSubcategory_obj_zero _ _).2 (by
        change PreservesColimitsIndexedBy
          (IndCanonicalRepresentative.smallKappaFilteredShapes.{u, u, u + 1} κ)
          ((SSet.functionSpaceVertexEquiv _ _).symm (SSet.functionSpaceVertexEquiv _ _ H₂))
        rwa [Equiv.symm_apply_apply])⟩
  have hResIso : Nonempty
      ((mapHomotopyCategory (Csub.ι ≫ (pre j).app spaces.{u}.op)).obj (HomotopyCategory.mk v₂) ≅
        (mapHomotopyCategory (Csub.ι ≫ (pre j).app spaces.{u}.op)).obj (HomotopyCategory.mk v₁)) := by
    rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk]
    have hv1 : (Csub.ι ≫ (pre j).app spaces.{u}.op).app (op ⦋0⦌) v₁ =
        SSet.functionSpaceVertexEquiv (U₀.obj A) spaces.{u}.op (j ≫ H₁) :=
      functionSpaceVertexEquiv_pre j H₁
    have hv2 : (Csub.ι ≫ (pre j).app spaces.{u}.op).app (op ⦋0⦌) v₂ =
        SSet.functionSpaceVertexEquiv (U₀.obj A) spaces.{u}.op (j ≫ H₂) :=
      functionSpaceVertexEquiv_pre j H₂
    rw [hv1, hv2]
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hjH
    exact hjH
  obtain ⟨hFull⟩ := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEquiv53510)).1.ordinary
  obtain ⟨iso⟩ := hResIso
  have hH : AreHomotopic H₂ H₁ := by
    rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    let isoSub : HomotopyCategory.mk v₂ ≅ HomotopyCategory.mk v₁ := hFull.preimageIso iso
    let isoFull := (mapHomotopyCategory Csub.ι).mapIso isoSub
    exact ⟨eqToIso (SSet.mapHomotopyCategory_obj_mk Csub.ι v₂).symm ≪≫ isoFull ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk Csub.ι v₁)⟩
  have hGop : AreHomotopic (SSet.opFunctor.map G') (SSet.opFunctor.map G) := by
    have h := hH.comp_left eI.inv
    have h1 : eI.inv ≫ H₂ = SSet.opFunctor.map G' := by
      dsimp only [H₂]; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h2 : eI.inv ≫ H₁ = SSet.opFunctor.map G := by
      dsimp only [H₁]; rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rwa [h1, h2] at h
  exact ⟨xInd, (areHomotopic_iff_op.1 hGop).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Remark 5.5.2.8.** Adapting the Ind-object / `κ`-compact restriction proof of Proposition
5.5.2.7 gives a localization-free proof of Proposition 5.5.2.2 for every presentable `∞`-category
`C : SSet.{u + 1}`: a functor `F : Cᵒᵖ ⟶ spaces.{u}` is representable (lies in the essential image
of the locally small Yoneda embedding) if and only if `F` preserves all `u`-small limits. -/
theorem isRepresentable_iff_preservesSmallLimits_via_ind
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (F : C.op ⟶ spaces.{u}) :
    (∃ U : C _⦋0⦌, AreHomotopic F (locallySmallRepresentedFunctor hC.1.1 U)) ↔
      PreservesSmallLimits.{u, u + 1} F := by
  let _ : C.op.Quasicategory := quasicategory_op
  constructor
  · rintro ⟨U, hU⟩
    exact (preservesSmallLimits_iff_of_areHomotopic hU).2
      (preservesSmallLimits_locallySmallRepresentedFunctor hC.1.1 U)
  · intro hF
    obtain ⟨κ, A, _, hA, e, he⟩ := exists_isKappaClosed_indObjects_equivalence_of_isPresentable hC
    let I : SSet.{u + 1} := (indObjects A κ : SSet.{u + 1})
    let _ : I.Quasicategory := fullSubcategory_quasicategory _
    let _ : I.op.Quasicategory := quasicategory_op
    have hlocI : IsLocallySmallQuasicategory.{u, u + 1} I :=
      (isIndAccessible_iff.1 ⟨κ, hA.isRegular, A, inferInstance, 𝟙 I,
        categoricalEquivalences.id_mem I⟩).1
    have heOp : categoricalEquivalences (SSet.opFunctor.map e) :=
      (categoricalEquivalences_op_iff e).2 he
    have hGLim : PreservesSmallLimits.{u, u + 1} (SSet.opFunctor.map e ≫ F) := by
      intro K _ q hq
      have hEq : q ≫ SSet.opFunctor.map e ≫ F = (q ≫ SSet.opFunctor.map e) ≫ F :=
        (Category.assoc _ _ _).symm
      rw [hEq]
      exact hF (q ≫ SSet.opFunctor.map e)
        ((isLimitDiagram_comp_iff_of_categoricalEquivalences heOp q).2 hq)
    obtain ⟨xInd, hxInd⟩ := exists_representingObject_indObjects_of_preservesSmallLimits hA hlocI
      (SSet.opFunctor.map e ≫ F) hGLim
    let U : C _⦋0⦌ := e.app (op ⦋0⦌) xInd
    have hRepLift : AreHomotopic
        (V.map (SSet.opFunctor.map e ≫ locallySmallRepresentedFunctor hC.1.1 U) ≫
          spacesValueUniverseLift.{u})
        (V.map (locallySmallRepresentedFunctor hlocI xInd) ≫ spacesValueUniverseLift.{u}) := by
      rw [V.map_comp, Category.assoc]
      have h1 := (areHomotopic_locallySmallRepresentedFunctor_printedCovariant hC.1.1 U).comp_left
        (V.map (SSet.opFunctor.map e))
      have heOpFF : SimplicialMap.IsFullyFaithful (SSet.opFunctor.map e) :=
        ((SimplicialMap.isGeometricEquivalence_iff _).1
          (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ heOp)).1
      have h2 := areHomotopic_comp_printedCovariantYonedaRestriction_of_isFullyFaithful
        (SSet.opFunctor.map e) heOpFF (SSet.opObjEquiv.symm xInd)
      have hEqU : (SSet.opFunctor.map e).app (op ⦋0⦌) (SSet.opObjEquiv.symm xInd) =
          SSet.opObjEquiv.symm U := rfl
      rw [hEqU] at h2
      exact h1.trans (h2.trans
        (areHomotopic_locallySmallRepresentedFunctor_printedCovariant hlocI xInd).symm)
    have hRepPull : AreHomotopic
        (SSet.opFunctor.map e ≫ locallySmallRepresentedFunctor hC.1.1 U)
        (locallySmallRepresentedFunctor hlocI xInd) := by
      let c₁ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom I.op).obj spaces.{u} :=
        SSet.const (SSet.functionSpaceVertexEquiv I.op spaces.{u}
          (SSet.opFunctor.map e ≫ locallySmallRepresentedFunctor hC.1.1 U))
      let c₂ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom I.op).obj spaces.{u} :=
        SSet.const (SSet.functionSpaceVertexEquiv I.op spaces.{u}
          (locallySmallRepresentedFunctor hlocI xInd))
      have hPre : AreHomotopic (V.map c₁ ≫ presheavesValueLift I)
          (V.map c₂ ≫ presheavesValueLift I) := by
        let ePt : (Δ[0] : SSet.{u + 2}) ≅ V.obj (Δ[0] : SSet.{u + 1}) :=
          { hom := SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))
            inv := stdSimplex.isTerminalObj₀.from _
            hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
            inv_hom_id := by
              apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
              apply ULift.ext; exact stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm) }
        have hPt : AreHomotopic (ePt.hom ≫ V.map c₁ ≫ presheavesValueLift I)
            (ePt.hom ≫ V.map c₂ ≫ presheavesValueLift I) := by
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
          have hEv (k : I.op ⟶ spaces.{u}) :
              SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) (printedPresheaves I)
                (ePt.hom ≫ V.map (SSet.const (X := (Δ[0] : SSet.{u + 1}))
                  (SSet.functionSpaceVertexEquiv I.op spaces.{u} k)) ≫
                  presheavesValueLift I) =
                (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) (printedPresheaves I))
                  (SSet.const (SSet.functionSpaceVertexEquiv (V.obj I.op) spaces.{u + 1}
                    (V.map k ≫ spacesValueUniverseLift.{u}))) := by
            congr 1
            rw [← presheavesValueLift_eval_vertex I k, Equiv.apply_symm_apply]
            have h1 : ePt.hom ≫ V.map (SSet.const (X := (Δ[0] : SSet.{u + 1}))
                (SSet.functionSpaceVertexEquiv I.op spaces.{u} k)) =
                SSet.const (ULift.up (SSet.functionSpaceVertexEquiv I.op spaces.{u} k)) := by
              change SSet.const _ ≫ _ = _
              rw [SSet.const_comp]
              rfl
            rw [← Category.assoc, h1, SSet.const_comp]
          dsimp only [c₁, c₂]
          rw [hEv, hEv]
          rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
            functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv] at hRepLift
          obtain ⟨iso⟩ := hRepLift
          let fconst := mapHomotopyCategory (curry (snd (Δ[0] : SSet.{u + 2}) (printedPresheaves I)))
          have hf (v : (printedPresheaves I) _⦋0⦌) :
              fconst.obj (HomotopyCategory.mk v) =
                HomotopyCategory.mk (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2})
                  (printedPresheaves I) (SSet.const v)) := by
            rw [SSet.mapHomotopyCategory_obj_mk]
            congr 1
            apply SSet.yonedaEquiv.symm.injective
            have h1 : SSet.yonedaEquiv.symm
                ((curry (snd (Δ[0] : SSet.{u + 2}) (printedPresheaves I))).app (op ⦋0⦌) v) =
                SSet.const v ≫ curry (snd (Δ[0] : SSet.{u + 2}) (printedPresheaves I)) := by
              apply SSet.yonedaEquiv.injective
              rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
            have h2 : SSet.yonedaEquiv.symm
                (SSet.functionSpaceVertexEquiv (Δ[0] : SSet.{u + 2}) (printedPresheaves I)
                  (SSet.const v)) =
                curry (fst (Δ[0] : SSet.{u + 2}) Δ[0] ≫ SSet.const v) := by
              apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]; rfl
            rw [h1, h2]
            apply uncurry_injective
            rw [uncurry_natural_left, uncurry_curry, uncurry_curry,
              CartesianMonoidalCategory.whiskerLeft_snd]
            exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
          exact ⟨eqToIso (hf _).symm ≪≫ fconst.mapIso iso ≪≫ eqToIso (hf _)⟩
        have h := hPt.comp_left ePt.inv
        rwa [← Category.assoc, Iso.inv_hom_id, Category.id_comp,
          ← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
      have hConst' : AreHomotopic c₁ c₂ :=
        areHomotopic_of_uliftFunctor_map (areHomotopic_of_comp_presheavesValueLift I hPre)
      rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact nonempty_vertex_iso hConst' (stdSimplex.obj₀Equiv.symm 0)
    have hCompHom : AreHomotopic (SSet.opFunctor.map e ≫ F)
        (SSet.opFunctor.map e ≫ locallySmallRepresentedFunctor hC.1.1 U) :=
      hxInd.trans hRepPull.symm
    obtain ⟨g, -, hge⟩ := (categoricalEquivalences_iff_exists_inverse (SSet.opFunctor.map e)).1 heOp
    have hge' : AreHomotopic (g ≫ SSet.opFunctor.map e) (𝟙 C.op) :=
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hge
    refine ⟨U, ?_⟩
    have h1 : AreHomotopic F ((g ≫ SSet.opFunctor.map e) ≫ F) := by
      simpa only [Category.id_comp] using (hge'.comp_right F).symm
    have h2 : AreHomotopic ((g ≫ SSet.opFunctor.map e) ≫ F)
        ((g ≫ SSet.opFunctor.map e) ≫ locallySmallRepresentedFunctor hC.1.1 U) := by
      simpa only [Category.assoc] using hCompHom.comp_left g
    have h3 : AreHomotopic ((g ≫ SSet.opFunctor.map e) ≫ locallySmallRepresentedFunctor hC.1.1 U)
        (locallySmallRepresentedFunctor hC.1.1 U) := by
      simpa only [Category.id_comp] using hge'.comp_right (locallySmallRepresentedFunctor hC.1.1 U)
    exact h1.trans (h2.trans h3)

/-- **HTT Remark 5.5.2.8 (printedCovariantYonedaRestriction form).** Equivalent statement in the
value-lifted `printedCovariantYonedaRestriction` predicate used by `ToposRepresentability`. -/
theorem isRepresentable_printedCovariant_iff_preservesSmallLimits_via_ind
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (F : C.op ⟶ spaces.{u}) :
    (∃ U : C _⦋0⦌, AreHomotopic
        ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ spacesValueUniverseLift.{u})
        (printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U))) ↔
      PreservesSmallLimits.{u, u + 1} F := by
  let _ : C.op.Quasicategory := quasicategory_op
  let _ : (V.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  constructor
  · rintro ⟨U, hU⟩
    have hPres : LargeUniverseToposSheaves.PreservesSmallLimits.{u, u + 2}
        (V.map F ≫ spacesValueUniverseLift.{u}) :=
      LargeUniverseToposSheaves.preservesSmallLimits_of_areHomotopic hU.symm
        (preservesSmallLimits_printedCovariantYonedaRestriction (SSet.opObjEquiv.symm U))
    intro K hK q hq
    refine (isLimitDiagram_spacesValueUniverseLift_iff (q ≫ F)).1 ?_
    have hLiftCone : liftLeftCone (q ≫ F) ≫ spacesValueUniverseLift.{u} =
        liftLeftCone q ≫ (V.map F ≫ spacesValueUniverseLift.{u}) := by
      unfold liftLeftCone; simp only [Category.assoc, Functor.map_comp]
    have _ : FunctorToTypes.Small.{u} (V.obj K) := fun m ↦
      small_of_injective (ULift.down_injective : Function.Injective (ULift.down : (V.obj K).obj m → K.obj m))
    exact hLiftCone.symm ▸ hPres (liftLeftCone q) ((isLimitDiagram_liftLeftCone_iff q).2 hq)
  · intro hF
    obtain ⟨U, hU⟩ := (isRepresentable_iff_preservesSmallLimits_via_ind hC F).2 hF
    refine ⟨U, ?_⟩
    exact ((areHomotopic_ulift_map hU).comp_right spacesValueUniverseLift.{u}).trans
      (areHomotopic_locallySmallRepresentedFunctor_printedCovariant hC.1.1 U)

end

end HigherToposTheory.IndRepresentability
