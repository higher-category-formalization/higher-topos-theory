module

public import HigherToposTheory.Chapter5.PresheafLimitsColimits
public import HigherToposTheory.Chapter5.ProductColimits
public import HigherToposTheory.Chapter6.CatInfinityStrictLimits
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter6.ProductInfinityTopos
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import all HigherToposTheory.Chapter4.SectionSpaceGluing
import all HigherToposTheory.Chapter5.AdjunctionEquivalences
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter6.LTopSubcategory
import all LeanFormalizations.InfinityCosmos.SimultaneousPrescribedExtensions
import all LeanFormalizations.Quasicategories.CategoricalEquivalences
import all LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all LeanFormalizations.Quasicategories.MappingSpacesKan
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Small products of ∞-topoi (HTT Proposition 6.3.2.1)

This module proves [HTT Proposition 6.3.2.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=621):
1. Any `u`-small product `∏ᶜ X` of ∞-topoi in `SSet.{u + 1}` is again an ∞-topos; this is
   `isInfinityTopos_pi` of `HigherToposTheory.Chapter6.ProductInfinityTopos`, used here.
2. The ∞-category `LTop.{u}` of ∞-topoi admits all `u`-small products
   (`admitsSmallProducts_LTop`), and the inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`
   preserves all `u`-small products (`preservesSmallProducts_LTop_ι`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### General product lemmas for simplicial sets and quasicategories -/

/-- The opposite of a simplicial product is canonically isomorphic to the product of the
opposites. -/
def opPiIso {ι : Type v} (C : ι → SSet.{v}) :
    (∏ᶜ C).op ≅ ∏ᶜ (fun i ↦ (C i).op) := by
  let : PreservesLimits opFunctor.{v} :=
    opEquivalence.{v}.symm.toAdjunction.rightAdjoint_preservesLimits
  exact PreservesProduct.iso opFunctor.{v} C

@[reassoc (attr := simp)]
theorem opPiIso_hom_π {ι : Type v} (C : ι → SSet.{v}) (i : ι) :
    (opPiIso C).hom ≫ Pi.π (fun j ↦ (C j).op) i = opFunctor.map (Pi.π C i) := by
  dsimp only [opPiIso, PreservesProduct.iso]
  exact piComparison_comp_π opFunctor.{v} C i

private theorem isColimitDiagram_postcomp_iso_iff {K C D : SSet.{v}}
    (c : simplicialRightCone K ⟶ C) (e : C ≅ D) :
    IsColimitDiagram c ↔ IsColimitDiagram (c ≫ e.hom) := by
  let b : K ⟶ C := simplicialRightConeDiagram.app K ≫ c
  have hT : ∀ (b' : K ⟶ C) (hb : b' = b),
      (simplicialUndercategoryHomEquiv b (simplicialUndercategory b')
        (eqToHom (congrArg simplicialUndercategory hb))).val =
        (simplicialUndercategoryHomEquiv b' (simplicialUndercategory b') (𝟙 _)).val := by
    rintro b' rfl; rfl
  have hPost1 : (simplicialUndercategoryHomEquiv (b ≫ e.hom) _
      (simplicialUndercategoryPostcomp b e.hom)).val =
      (simplicialUndercategoryHomEquiv b _ (𝟙 _)).val ≫ e.hom := by
    simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_postcomp b e.hom (𝟙 _)
  have hPost2 : (simplicialUndercategoryHomEquiv ((b ≫ e.hom) ≫ e.inv) _
      (simplicialUndercategoryPostcomp (b ≫ e.hom) e.inv)).val =
      (simplicialUndercategoryHomEquiv (b ≫ e.hom) _ (𝟙 _)).val ≫ e.inv := by
    simpa only [Category.id_comp] using simplicialUndercategoryHomEquiv_postcomp (b ≫ e.hom) e.inv (𝟙 _)
  let eSlice : simplicialUndercategory b ≅ simplicialUndercategory (b ≫ e.hom) :=
    { hom := simplicialUndercategoryPostcomp b e.hom
      inv := simplicialUndercategoryPostcomp (b ≫ e.hom) e.inv ≫
        eqToHom (congrArg simplicialUndercategory (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]))
      hom_inv_id := by
        apply (simplicialUndercategoryHomEquiv b _).injective
        apply Subtype.ext
        rw [← Category.assoc, simplicialUndercategoryHomEquiv_naturality,
          hT _ (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]),
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
          simplicialUndercategoryHomEquiv_naturality, hPost2,
          ← Category.assoc, ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id,
          hPost1, Category.assoc, e.hom_inv_id, Category.comp_id]
      inv_hom_id := by
        apply (simplicialUndercategoryHomEquiv (b ≫ e.hom) _).injective
        apply Subtype.ext
        rw [simplicialUndercategoryHomEquiv_postcomp,
          simplicialUndercategoryHomEquiv_naturality,
          hT _ (by rw [Category.assoc, e.hom_inv_id, Category.comp_id]),
          ← simplicialUndercategoryHomEquiv_naturality, Category.comp_id, hPost2]
        simp only [Category.assoc, e.inv_hom_id, Category.comp_id] }
  have hcb : simplicialJoinInl K Δ[0] ≫ c = b := rfl
  have hcbe : simplicialJoinInl K Δ[0] ≫ c ≫ e.hom = b ≫ e.hom := by
    rw [← Category.assoc]; rfl
  have hV : eSlice.hom.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv b).symm ⟨c, hcb⟩) =
      (simplicialUndercategoryVertexEquiv (b ≫ e.hom)).symm ⟨c ≫ e.hom, hcbe⟩ := by
    apply (simplicialUndercategoryVertexEquiv (b ≫ e.hom)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_postcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have h1 : IsColimitDiagram c ↔ IsInitial (simplicialUndercategory b)
      ((simplicialUndercategoryVertexEquiv b).symm ⟨c, hcb⟩) := by
    change _ ↔ IsInfinityColimit b _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have h2 : IsColimitDiagram (c ≫ e.hom) ↔ IsInitial (simplicialUndercategory (b ≫ e.hom))
      ((simplicialUndercategoryVertexEquiv (b ≫ e.hom)).symm ⟨c ≫ e.hom, hcbe⟩) := by
    change _ ↔ IsInfinityColimit (b ≫ e.hom) _
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  rw [h1, h2, ← hV]
  exact isInitial_iff_of_iso eSlice _

/-- A simplicial limit diagram in a product is detected pointwise in each factor. Unlike
`isLimitDiagram_pi_iff`, the factors need not be quasicategories. -/
theorem isLimitDiagram_pi_iff' {ι : Type v} {C : ι → SSet.{v}} {K : SSet.{v}}
    (q : simplicialLeftCone K ⟶ ∏ᶜ C) :
    IsLimitDiagram q ↔ ∀ i : ι, IsLimitDiagram (q ≫ Pi.π C i) := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite,
    isColimitDiagram_postcomp_iso_iff (oppositeLimitConeDiagram q) (opPiIso C),
    isColimitDiagram_pi_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Category.assoc, opPiIso_hom_π, isLimitDiagram_iff_isColimitDiagram_opposite]
  have hEq : oppositeLimitConeDiagram q ≫ opFunctor.map (Pi.π C i) =
      oppositeLimitConeDiagram (q ≫ Pi.π C i) := by
    dsimp only [oppositeLimitConeDiagram]
    rw [Category.assoc, ← opFunctor.map_comp]
  rw [hEq]

/-- Pointwise existence of limits in a simplicial product. -/
theorem exists_isInfinityLimit_pi {ι : Type v} {C : ι → SSet.{v}} {K : SSet.{v}}
    (p : K ⟶ ∏ᶜ C) (h : ∀ i : ι, ∃ c, IsInfinityLimit (p ≫ Pi.π C i) c) :
    ∃ c, IsInfinityLimit p c := by
  have hCone : ∀ i : ι, ∃ q : simplicialLeftCone K ⟶ C i,
      simplicialLeftConeDiagram.app K ≫ q = p ≫ Pi.π C i ∧ IsLimitDiagram q := fun i ↦ by
    obtain ⟨c, hc⟩ := h i
    exact ⟨(simplicialOvercategoryVertexEquiv _ c).val,
      (simplicialOvercategoryVertexEquiv _ c).property,
      (isInfinityLimit_iff_isLimitDiagram _ c).1 hc⟩
  choose q hq hLim using hCone
  let qProd : simplicialLeftCone K ⟶ ∏ᶜ C := Pi.lift q
  have hDiag : simplicialLeftConeDiagram.app K ≫ qProd = p := by
    apply Pi.hom_ext; intro i
    rw [Category.assoc, Pi.lift_comp_π, hq i]
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨qProd, hDiag⟩, ?_⟩
  rw [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
  apply (isLimitDiagram_pi_iff' qProd).2
  intro i
  rw [Pi.lift_comp_π]
  exact hLim i

/-- If a functor `F : C ⟶ D` between quasicategories preserves SOME limit cone of a given
diagram `p` in `C`, then it preserves EVERY limit cone of `p`. -/
theorem isLimitDiagram_postcomp_of_exists_preserved_limit {K C D : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    {q₁ q₂ : simplicialLeftCone K ⟶ C}
    (hBase : simplicialLeftConeDiagram.app K ≫ q₁ = simplicialLeftConeDiagram.app K ≫ q₂)
    (h₁ : IsLimitDiagram q₁) (h₂ : IsLimitDiagram q₂) (hF₁ : IsLimitDiagram (q₁ ≫ F)) :
    IsLimitDiagram (q₂ ≫ F) := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  apply (isLimitDiagram_iff_isColimitDiagram_opposite (q₂ ≫ F)).2
  have hOp₁ : IsColimitDiagram (oppositeLimitConeDiagram q₁) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q₁).1 h₁
  have hOp₂ : IsColimitDiagram (oppositeLimitConeDiagram q₂) :=
    (isLimitDiagram_iff_isColimitDiagram_opposite q₂).1 h₂
  have hOpF₁ : IsColimitDiagram (oppositeLimitConeDiagram q₁ ≫ opFunctor.map F) := by
    have hEq : oppositeLimitConeDiagram q₁ ≫ opFunctor.map F = oppositeLimitConeDiagram (q₁ ≫ F) := by
      dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
    rw [hEq]
    exact (isLimitDiagram_iff_isColimitDiagram_opposite (q₁ ≫ F)).1 hF₁
  have hOpF₂ : oppositeLimitConeDiagram q₂ ≫ opFunctor.map F = oppositeLimitConeDiagram (q₂ ≫ F) := by
    dsimp only [oppositeLimitConeDiagram]; rw [Category.assoc, ← opFunctor.map_comp]
  rw [← hOpF₂]
  let p : K.op ⟶ C.op := simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q₁
  have hBaseOp : simplicialRightConeDiagram.app K.op ≫ oppositeLimitConeDiagram q₂ = p := by
    dsimp only [p, oppositeLimitConeDiagram]
    rw [← Category.assoc, ← Category.assoc, simplicialLeftConeOpIso_inv_diagram,
      ← opFunctor.map_comp, ← opFunctor.map_comp, hBase]
  let c₁ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨oppositeLimitConeDiagram q₁, rfl⟩
  let c₂ : (simplicialUndercategory p) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv p).symm ⟨oppositeLimitConeDiagram q₂, hBaseOp⟩
  have hc₁ : IsInitial (simplicialUndercategory p) c₁ := by
    change IsInfinityColimit p c₁
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hOp₁
  have hc₂ : IsInitial (simplicialUndercategory p) c₂ := by
    change IsInfinityColimit p c₂
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hOp₂
  obtain ⟨eSimp, heSrc, heTgt, ⟨invE⟩⟩ := exists_edge_invStruct_of_isInitial hc₁ hc₂
  let e : Edge c₁ c₂ := Edge.mk eSimp heSrc heTgt
  have heInv : Nonempty e.InvStruct := by
    have hCast : ∀ {X : SSet.{v}} {x₀ x₁ y₀ y₁ : X _⦋0⦌} {a : Edge x₀ x₁} {b : Edge y₀ y₁},
        a.edge = b.edge → Nonempty a.InvStruct → Nonempty b.InvStruct := by
      rintro X _ _ _ _ ⟨ed, rfl, rfl⟩ ⟨ed', rfl, rfl⟩ h; dsimp only at h; subst h; exact id
    exact hCast (a := Edge.mk' eSimp) (b := e) rfl ⟨invE⟩
  let post := simplicialUndercategoryPostcomp p (opFunctor.map F)
  let : (simplicialUndercategory (p ≫ opFunctor.map F)).Quasicategory :=
    quasicategory_simplicialUndercategory (p ≫ opFunctor.map F)
  have hImg₁ : IsInitial (simplicialUndercategory (p ≫ opFunctor.map F)) (post.app (op ⦋0⦌) c₁) := by
    change IsInfinityColimit (p ≫ opFunctor.map F) (post.app (op ⦋0⦌) c₁)
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    dsimp only [c₁]
    rw [Equiv.apply_symm_apply]
    exact hOpF₁
  have hImg₂ : IsInitial (simplicialUndercategory (p ≫ opFunctor.map F)) (post.app (op ⦋0⦌) c₂) :=
    isInitial_of_invStruct hImg₁ (e.map post) ⟨heInv.some.map post⟩
  have hFinal := (isInfinityColimit_iff_isColimitDiagram (p ≫ opFunctor.map F) (post.app (op ⦋0⦌) c₂)).1 hImg₂
  rw [simplicialUndercategoryVertexEquiv_postcomp] at hFinal
  dsimp only [c₂] at hFinal
  rwa [Equiv.apply_symm_apply] at hFinal

/-! ### `LTop` morphism detection for products and HTT Proposition 6.3.2.1 -/

/-- Each projection out of a `u`-small product of quasicategories is an `LTop`-morphism. -/
theorem isLTopMorphism_pi_proj {ι : Type (u + 1)} (X : ι → SSet.{u + 1}) (i : ι) :
    IsLTopMorphism.{u} (Limits.Pi.π X i) :=
  ⟨fun {_} _ c hc ↦ (isColimitDiagram_pi_iff c).1 hc i,
   fun _ _ q hq ↦ (isLimitDiagram_pi_iff' q).1 hq i⟩

/-- A functor into a `u`-small product of quasicategories is an `LTop`-morphism if and only if
each of its coordinates is an `LTop`-morphism. -/
theorem isLTopMorphism_into_pi_iff {ι : Type (u + 1)} {Z : SSet.{u + 1}} (X : ι → SSet.{u + 1})
    (f : Z ⟶ ∏ᶜ X) :
    IsLTopMorphism.{u} f ↔ ∀ i : ι, IsLTopMorphism.{u} (f ≫ Limits.Pi.π X i) := by
  constructor
  · intro hf i
    exact hf.comp (isLTopMorphism_pi_proj X i)
  · intro h
    refine ⟨fun {_} _ c hc ↦ ?_, fun K _ q hq ↦ ?_⟩
    · apply (isColimitDiagram_pi_iff (c ≫ f)).2
      intro i
      rw [Category.assoc]
      exact (h i).1 c hc
    · apply (isLimitDiagram_pi_iff' (q ≫ f)).2
      intro i
      rw [Category.assoc]
      exact (h i).2 K q hq

private def productConeArrow {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    {x y : ProductConePoset (ULift.{u + 2} I)} (h : x ≤ y) :
    ((optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj x).1 ⟶
      ((optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj y).1 :=
  match x, y, h with
  | none, none, _ => 𝟙 _
  | none, some j, _ => Limits.Pi.π (fun k : I ↦ (C k).1) j.down
  | some _, some _, hle => eqToHom (congrArg (fun a : I ↦ (C a).1) (congrArg ULift.down (productConePoset_some_eq hle)))
  | some _, none, hle => (productConePoset_not_some_le_none hle).elim

private theorem isLTopMorphism_productConeArrow {I : Type (u + 1)} (C : I → SmallQuasicategory.{u + 1})
    {x y : ProductConePoset (ULift.{u + 2} I)} (h : x ≤ y) :
    IsLTopMorphism.{u} (productConeArrow C h) := by
  cases x with
  | none =>
    cases y with
    | none => exact isLTopMorphism_id _
    | some j => exact isLTopMorphism_pi_proj (fun k : I ↦ (C k).1) j.down
  | some j =>
    cases y with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some k =>
      have hjk := productConePoset_some_eq h
      subst hjk
      exact isLTopMorphism_id _

private theorem largeCatInfinityProductFunctor_map_eq {I : Type (u + 1)}
    (C : I → SmallQuasicategory.{u + 1}) {x y : ProductConePoset (ULift.{u + 2} I)}
    (h : x ≤ y) :
    (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).map (homOfLE h) =
      (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ (productConeArrow C h)) := by
  cases x with
  | none =>
    cases y with
    | none =>
      let X0 : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
        (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj none
      change 𝟙 X0 = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X0 X0 (𝟙 X0.1))
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_id]
      exact eHomEquiv_id SSet.{u + 2} X0
    | some j => rfl
  | some j =>
    cases y with
    | none => exact (productConePoset_not_some_le_none h).elim
    | some k =>
      have hjk := productConePoset_some_eq h
      subst hjk
      let X0 : ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1} :=
        (optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C).obj (some j)
      change 𝟙 X0 = (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv X0 X0 (𝟙 X0.1))
      apply (eHomEquiv SSet.{u + 2}).injective
      rw [Equiv.apply_symm_apply, catInfinity.homPointEquiv_id]
      exact eHomEquiv_id SSet.{u + 2} X0

/-- Every edge of `simplicialLeftCone (nerve (Discrete J))` mapped by
`largeCatInfinityProductCone C` lies in `LTop.{u}` when all factors `C i` are ∞-topoi. -/
private theorem largeCatInfinityProductCone_factors_LTop {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsInfinityTopos.{u, u + 1} (C i).1) :
    ∃ qL : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ LTop.{u},
      qL ≫ LTop.{u}.ι = largeCatInfinityProductCone C := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  let q := largeCatInfinityProductCone C
  let F := optionULiftDownFunctor I ⋙ largeCatInfinityProductFunctor C
  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPTopos : IsInfinityTopos.{u, u + 1} P.1 :=
    isInfinityTopos_pi (X := fun i : I ↦ (C i).1) hC
  have hToposObj (x : ProductConePoset J) : IsInfinityTopos.{u, u + 1} (F.obj x).1 := by
    cases x with
    | none => exact hPTopos
    | some j => exact hC j.down
  have hVert : ∀ v : (simplicialLeftCone (nerve (Discrete J))) _⦋0⦌,
      q.app (op ⦋0⦌) v ∈ LTop.{u}.obj (op ⦋0⦌) := by
    intro v
    rw [mem_LTop_vertex_iff]
    have hEval : catInfinity.vertexEquiv (q.app (op ⦋0⦌) v) =
        F.obj (((nerveLeftCone (productConeInPoset J)).app (op ⦋0⦌) v).obj 0) :=
      (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [hEval]
    exact hToposObj _
  have hEdge : ∀ e : (simplicialLeftCone (nerve (Discrete J))) _⦋1⦌,
      q.app (op ⦋1⦌) e ∈ LTop.{u}.obj (op ⦋1⦌) := by
    intro e
    let arr : ComposableArrows (ProductConePoset J) 1 :=
      (nerveLeftCone (productConeInPoset J)).app (op ⦋1⦌) e
    have hSrc : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 0) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (1 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (1 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (1 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    have hTgt : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e)) =
        F.obj (arr.obj 1) := by
      have hN := NatTrans.naturality_apply (nerveMap F ≫ ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1}))
        (SimplexCategory.δ (0 : Fin 2)).op arr
      have hD : (largeCatInfinity.{u}).δ (0 : Fin 2) (q.app (op ⦋1⦌) e) =
          (nerveMap F ≫ ordinaryToSimplicialNerve
            (ForgetEnrichment SSet.{u + 2} catInfinitySimplicial.{u + 1})).app (op ⦋0⦌)
            ((nerve (ProductConePoset J)).δ (0 : Fin 2) arr) := hN.symm
      rw [hD]
      exact (coherentNerveVertexEquiv_eval _).trans
        (ordinaryChainSimplex_obj ((nerveMap F).app (op ⦋0⦌) _) ⟨⟨0⟩⟩)
    rw [mem_LTop_edge_iff]
    refine ⟨by rw [hSrc]; exact hToposObj _, by rw [hTgt]; exact hToposObj _, ?_⟩
    have hle : arr.obj 0 ≤ arr.obj 1 := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    let fArr := productConeArrow C hle
    have hEqF : (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩ = fArr := by
      apply (catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm.injective
      rw [catInfinity.edgeEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
      apply (SSet.unitHomEquiv _).symm.injective
      rw [coherentNerveEdgeEquiv_apply, Equiv.symm_apply_apply]
      have hRHS : (SSet.unitHomEquiv _).symm
          ((catInfinity.homVertexEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm fArr) =
          catInfinity.homPointEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)) fArr := by
        simp [catInfinity.homVertexEquiv]
      rw [hRHS]
      have hY : SSet.yonedaEquiv (SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e)) =
          ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr) := Equiv.apply_symm_apply _ _
      have hMap := ordinaryChainSimplex_map ((nerveMap F).app (op ⦋1⦌) arr)
        ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide : (0 : Fin 2) ≤ 1)
      have hFMap : (((nerveMap F).app (op ⦋1⦌) arr).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) =
          (eHomEquiv SSet.{u + 2}).symm (catInfinity.homPointEquiv _ _ fArr) := by
        change F.map (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1))) = _
        have hSub : arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)) = homOfLE hle :=
          Subsingleton.elim _ _
        rw [hSub]
        exact largeCatInfinityProductFunctor_map_eq C hle
      have hGen : ∀ (G : EnrichedFunctor SSet.{u + 2} (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
          catInfinitySimplicial.{u + 1}) (hG : G = ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr))
          (h0 : G.obj ⟨⟨0⟩⟩ = F.obj (arr.obj 0)) (h1 : G.obj ⟨⟨1⟩⟩ = F.obj (arr.obj 1)),
          RightMappingComparison.homMap (a := ⟨⟨0⟩⟩) (b := ⟨⟨1⟩⟩) G h0 h1 =
            SemiCartesianMonoidalCategory.toUnit _ ≫ catInfinity.homPointEquiv _ _ fArr := by
        rintro G rfl h0 h1
        change (ordinaryChainSimplex ((nerveMap F).app (op ⦋1⦌) arr)).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ 𝟙 _ = _
        rw [Category.comp_id, hMap, hFMap, Equiv.apply_symm_apply]
      have hHomMap := hGen _ hY (by rw [hY]; rfl) (by rw [hY]; rfl)
      rw [hHomMap, ← Category.assoc,
        show coherentIntervalPathIso.hom ≫ SemiCartesianMonoidalCategory.toUnit _ = 𝟙 (𝟙_ SSet.{u + 2}) from
          SemiCartesianMonoidalCategory.toUnit_unique _ _, Category.id_comp]
    have hEdgeF : catInfinityOneSimplexFunctor (q.app (op ⦋1⦌) e) =
        eqToHom (congrArg Subtype.val hSrc) ≫ fArr ≫ eqToHom (congrArg Subtype.val hTgt.symm) := by
      have h := catInfinity_edgeEquiv_symm_eqToHom (C₀' := F.obj (arr.obj 0))
        (C₁' := F.obj (arr.obj 1)) rfl rfl (q.app (op ⦋1⦌) e) hSrc hTgt
      let ce : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from F.obj (arr.obj 0))
          (F.obj (arr.obj 1)) :=
        ⟨SSet.yonedaEquiv.symm (q.app (op ⦋1⦌) e),
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hSrc,
          by rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]; exact hTgt⟩
      have h' := congrArg (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1)))
        (Subtype.ext h.symm : ce = (catInfinity.edgeEquiv (F.obj (arr.obj 0)) (F.obj (arr.obj 1))).symm _)
      rw [Equiv.apply_symm_apply] at h'
      have h'' := h'.symm.trans hEqF
      have hCancel := congrArg (fun m ↦ eqToHom (congrArg Subtype.val hSrc) ≫ m ≫
        eqToHom (congrArg Subtype.val hTgt.symm)) h''
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hCancel
    rw [hEdgeF]
    exact isLTopMorphism_of_eqToHom_both (congrArg Subtype.val hSrc) (congrArg Subtype.val hTgt.symm)
      (isLTopMorphism_productConeArrow C hle)
  refine ⟨Subcomplex.lift q (by
    rintro d _ ⟨x, rfl⟩
    cases d with
    | op d =>
      apply isVertexEdgeDetermined_LTop.{u} (q.app (op d) x)
      · intro v
        have := NatTrans.naturality_apply q (SimplexCategory.const ⦋0⦌ d v).op x
        rw [← this]; exact hVert _
      · intro α
        have := NatTrans.naturality_apply q α.op x
        rw [← this]; exact hEdge _), Subcomplex.lift_ι _ _⟩

/-- **HTT Proposition 6.3.2.1 (last sentence).** For a small family of ∞-topoi `C i`, the
product `∏ C i` with its projections, i.e. the cone `largeCatInfinityProductCone C` in
`Cat̂∞` (with apex `largeCatInfinityProductCone_point` and legs
`largeCatInfinityProductCone_edge`), factors through `LTop.{u}` and is a product (limit)
diagram there. -/
theorem exists_isLimitDiagram_LTop_productCone {ι : Type u}
    (C : ULift.{u + 1} ι → SmallQuasicategory.{u + 1})
    (hC : ∀ i, IsInfinityTopos.{u, u + 1} (C i).1) :
    ∃ q : simplicialLeftCone (nerve (Discrete (ULift.{u + 2} (ULift.{u + 1} ι)))) ⟶ LTop.{u},
      q ≫ LTop.{u}.ι = largeCatInfinityProductCone C ∧ IsLimitDiagram q := by
  let I := ULift.{u + 1} ι
  let J := ULift.{u + 2} I
  obtain ⟨qJ, hqJ⟩ := largeCatInfinityProductCone_factors_LTop C hC
  refine ⟨qJ, hqJ, ?_⟩

  let P : SmallQuasicategory.{u + 1} :=
    ⟨∏ᶜ (fun i : I ↦ (C i).1), quasicategory_pi_of_factors (fun i ↦ (C i).2)⟩
  have hPt : catInfinity.vertexEquiv (SSet.yonedaEquiv
      (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ LTop.{u}.ι)) = P := by
    rw [hqJ, largeCatInfinityProductCone_point, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply isLimitDiagram_LTop_of_detection qJ (by rw [hqJ]; exact isLimitDiagram_largeCatInfinityProductCone C)
  intro Z hZ f hf
  apply isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hPt)
  apply (isLTopMorphism_into_pi_iff (fun i : I ↦ (C i).1) _).2
  intro i
  let k : (nerve (Discrete J)) _⦋0⦌ := nerveEquiv.symm (Discrete.mk (ULift.up i))
  have hfk := hf k
  have hEdgeEq : leftConeEdge (qJ ≫ LTop.{u}.ι) k =
      ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val := by
    rw [hqJ]
    exact largeCatInfinityProductCone_edge C k
  have hSrcEq : (largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k)) =
      SSet.yonedaEquiv (simplicialLeftConePoint.app (nerve (Discrete J)) ≫ qJ ≫ LTop.{u}.ι) := by
    rw [hEdgeEq, hqJ, largeCatInfinityProductCone_point]
    have h1 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.1
    apply catInfinity.vertexEquiv.injective
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    change catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2)
      (SSet.yonedaEquiv ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).val)) = P
    rw [← SSet.yonedaEquiv_naturality] at h1
    exact h1
  have hTgtEq : catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2)
      (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))) = C i := by
    rw [hEdgeEq]
    have h0 := ((catInfinity.edgeEquiv P (C i)).symm (Limits.Pi.π (fun j : I ↦ (C j).1) i)).property.2
    rw [← SSet.yonedaEquiv_naturality] at h0
    exact h0
  have hFComp : f ≫ eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i =
      (f ≫ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq.symm)) ≫
        catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))) ≫
        eqToHom (congrArg Subtype.val hTgtEq) := by
    have hFun : catInfinityOneSimplexFunctor (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k)) =
        eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ Limits.Pi.π (fun j : I ↦ (C j).1) i ≫
        eqToHom (congrArg Subtype.val hTgtEq.symm) := by
      have hSymm := catInfinity_edgeEquiv_symm_eqToHom (C₀' := P) (C₁' := C i) rfl rfl
        (SSet.yonedaEquiv (leftConeEdge (qJ ≫ LTop.{u}.ι) k))
        ((congrArg catInfinity.vertexEquiv hSrcEq).trans hPt) hTgtEq
      rw [Equiv.symm_apply_apply] at hSymm
      have hInj := (catInfinity.edgeEquiv P (C i)).symm.injective (Subtype.ext (hSymm.trans hEdgeEq))
      have hRes := congrArg (fun m ↦ eqToHom (congrArg Subtype.val (congrArg catInfinity.vertexEquiv hSrcEq)) ≫
        eqToHom (congrArg Subtype.val hPt) ≫ m ≫ eqToHom (congrArg Subtype.val hTgtEq.symm)) hInj
      simpa only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp, Category.comp_id] using hRes
    rw [hFun]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl, Category.comp_id]
  rw [Category.assoc, hFComp]
  exact isLTopMorphism_of_eqToHom_right (congrArg Subtype.val hTgtEq.symm)
    (by simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hfk)

/-- **HTT Proposition 6.3.2.1 (existence of products in `LTop`).** The ∞-category `LTop.{u}`
admits all `u`-small products, and every such product has a limit cone preserved by the
inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`. -/
theorem exists_preserved_smallProduct_LTop (A : Type (u + 2)) [Small.{u} A]
    (X : A → (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    ∃ q : simplicialLeftCone (nerve (Discrete A)) ⟶ LTop.{u},
      simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X ∧
        IsLimitDiagram q ∧ IsLimitDiagram (q ≫ LTop.{u}.ι) := by
  let e : A ≃ ULift.{u + 2} (ULift.{u + 1} (Shrink.{u} A)) :=
    (equivShrink.{u} A).trans (Equiv.ulift.symm.trans Equiv.ulift.symm)
  let I := ULift.{u + 1} (Shrink.{u} A)
  let J := ULift.{u + 2} I
  let eCat : Discrete A ≌ Discrete J := Discrete.equivalence e
  let eNerve : nerve (Discrete A) ≅ nerve (Discrete J) :=
    { hom := nerveMap eCat.functor
      inv := nerveMap eCat.inverse
      hom_inv_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete A)
        funext i; exact Discrete.ext (e.symm_apply_apply (c.obj i).as)
      inv_hom_id := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
        apply nerve.ext_of_isThin (C := Discrete J)
        funext i; exact Discrete.ext (e.apply_symm_apply (c.obj i).as) }
  let C : I → SmallQuasicategory.{u + 1} := fun i ↦
    catInfinity.vertexEquiv (LTop.{u}.ι.app (op ⦋0⦌) (X (e.symm (ULift.up i))))
  have hC : ∀ i, IsInfinityTopos.{u, u + 1} (C i).1 := fun i ↦
    (mem_LTop_vertex_iff _).1 (X (e.symm (ULift.up i))).property
  obtain ⟨qJ, hqJ, hqJlim⟩ := exists_isLimitDiagram_LTop_productCone C hC
  let qA : simplicialLeftCone (nerve (Discrete A)) ⟶ LTop.{u} :=
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ qJ
  have hqAIota : qA ≫ LTop.{u}.ι =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫
        largeCatInfinityProductCone C := by
    dsimp only [qA]; rw [Category.assoc, hqJ]
  have hBase : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ qA = discreteDiagram X := by
    apply (cancel_mono LTop.{u}.ι).1
    rw [Category.assoc, hqAIota]
    change (simplicialJoinInr (Δ[0] : SSet.{u + 2}) (nerve (Discrete A)) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom)) ≫
      largeCatInfinityProductCone C = _
    rw [simplicialJoinInr_naturality, Category.assoc]
    change eNerve.hom ≫ simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫
      largeCatInfinityProductCone C = _
    rw [largeCatInfinityProductCone_diagram]
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, ← Category.assoc (discreteNerveVertex A a),
      discreteNerveVertex_comp_discreteDiagram]
    have hV : discreteNerveVertex A a ≫ eNerve.hom = discreteNerveVertex J (e a) := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_comp]; exact ComposableArrows.ext₀ rfl
    rw [hV, discreteNerveVertex_comp_discreteDiagram]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    dsimp only [C]
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have hLimJ : IsLimitDiagram qJ := hqJlim
  have hTransport {S : SSet.{u + 2}} (r : simplicialLeftCone (nerve (Discrete J)) ⟶ S)
      (hr : IsLimitDiagram r) :
      IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r) := by
    let rA := simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ r
    let bA : nerve (Discrete A) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ rA
    let bJ : nerve (Discrete J) ⟶ S := simplicialLeftConeDiagram.app (nerve (Discrete J)) ≫ r
    have hb : bA = eNerve.hom ≫ bJ := by
      dsimp only [bA, bJ, rA]; rw [← Category.assoc]
      change (simplicialJoinInr Δ[0] (nerve (Discrete A)) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ eNerve.hom)) ≫ r = _
      rw [simplicialJoinInr_naturality, Category.assoc]; rfl
    let hHom : simplicialOvercategory bA ⟶ simplicialOvercategory bJ :=
      (simplicialOvercategoryHomEquiv bJ _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.inv) ≫
          (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bA _ (𝟙 _)).property, hb,
            ← Category.assoc, eNerve.inv_hom_id, Category.id_comp]⟩
    let hInv : simplicialOvercategory bJ ⟶ simplicialOvercategory bA :=
      (simplicialOvercategoryHomEquiv bA _).symm
        ⟨simplicialJoinBifunctor.map (𝟙 _ ×ₘ eNerve.hom) ≫
          (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).val, by
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
            (simplicialOvercategoryHomEquiv bJ _ (𝟙 _)).property, hb]⟩
    let hIso : simplicialOvercategory bA ≅ simplicialOvercategory bJ :=
      { hom := hHom, inv := hInv
        hom_inv_id := by
          apply (simplicialOvercategoryHomEquiv bA _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hInv]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hHom ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
              (𝟙 _ ×ₘ eNerve.hom) ≫ (hHom ×ₘ 𝟙 (nerve (Discrete J))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hHom]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bA) ×ₘ eNerve.hom) ≫
              (𝟙 _ ×ₘ eNerve.inv) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp]
        inv_hom_id := by
          apply (simplicialOvercategoryHomEquiv bJ _).injective; apply Subtype.ext
          rw [simplicialOvercategoryHomEquiv_naturality]; dsimp only [hHom]
          rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hSwap : (hInv ×ₘ 𝟙 (nerve (Discrete J))) ≫ (𝟙 _ ×ₘ eNerve.inv) =
              (𝟙 _ ×ₘ eNerve.inv) ≫ (hInv ×ₘ 𝟙 (nerve (Discrete A))) := by ext <;> simp
          rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality]
          dsimp only [hInv]
          rw [Category.comp_id, Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
          have hCancel : (𝟙 (simplicialOvercategory bJ) ×ₘ eNerve.inv) ≫
              (𝟙 _ ×ₘ eNerve.hom) = 𝟙 _ := by ext <;> simp
          rw [hCancel, simplicialJoinBifunctor.map_id, Category.id_comp] }
    let xJ : (simplicialOvercategory bJ) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bJ).symm ⟨r, rfl⟩
    let xA : (simplicialOvercategory bA) _⦋0⦌ := (simplicialOvercategoryVertexEquiv bA).symm ⟨rA, rfl⟩
    have hMap : hIso.inv.app (op ⦋0⦌) xJ = xA := by
      apply (simplicialOvercategoryVertexEquiv bA).injective; apply Subtype.ext
      rw [simplicialOvercategoryVertexEquiv_apply_val, simplicialOvercategoryVertexEquiv_apply_val]
      have hY : SSet.yonedaEquiv.symm (hIso.inv.app (op ⦋0⦌) xJ) = SSet.yonedaEquiv.symm xJ ≫ hIso.inv := by
        apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rw [hY, simplicialOvercategoryHomEquiv_naturality]; dsimp only [hIso, hInv]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Functor.map_comp]
      have hSwap : (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete A))) ≫ (𝟙 _ ×ₘ eNerve.hom) =
          (𝟙 (Δ[0] : SSet.{u + 2}) ×ₘ eNerve.hom) ≫ (SSet.yonedaEquiv.symm xJ ×ₘ 𝟙 (nerve (Discrete J))) := by
        ext <;> simp
      rw [hSwap, Functor.map_comp, Category.assoc, ← simplicialOvercategoryHomEquiv_naturality,
        Category.comp_id]
      have hxJ : (simplicialOvercategoryHomEquiv bJ Δ[0] (SSet.yonedaEquiv.symm xJ)).val = r := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      have hxA : (simplicialOvercategoryHomEquiv bA Δ[0] (SSet.yonedaEquiv.symm xA)).val = rA := by
        rw [← simplicialOvercategoryVertexEquiv_apply_val]; exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)
      rw [hxJ, hxA]
    have hLimJ' : IsFinal (simplicialOvercategory bJ) xJ :=
      (isInfinityLimit_iff_isLimitDiagram bJ xJ).2 (by rw [Equiv.apply_symm_apply]; exact hr)
    have hLimA : IsFinal (simplicialOvercategory bA) xA := by
      rw [← hMap]; exact IsFinal.map_iso hLimJ' hIso.symm
    have hRes := (isInfinityLimit_iff_isLimitDiagram bA xA).1 hLimA
    rwa [Equiv.apply_symm_apply] at hRes
  refine ⟨qA, hBase, hTransport qJ hLimJ, ?_⟩
  rw [hqAIota]
  exact hTransport (largeCatInfinityProductCone C) (isLimitDiagram_largeCatInfinityProductCone C)

/-- **HTT Proposition 6.3.2.1 (part 1).** The ∞-category `LTop.{u}` admits all `u`-small products. -/
theorem admitsSmallProducts_LTop :
    AdmitsSmallProducts.{u, u + 2} (LTop.{u} : SSet.{u + 2}) := by
  intro A _ X
  obtain ⟨q, hBase, hLim, _⟩ := exists_preserved_smallProduct_LTop A X
  exact ⟨q, hBase, hLim⟩

/-- **HTT Proposition 6.3.2.1 (part 2).** The inclusion `LTop.{u}.ι : LTop.{u} ⟶ largeCatInfinity.{u}`
preserves all `u`-small products. -/
theorem preservesSmallProducts_LTop_ι :
    PreservesSmallProducts.{u, u + 2} LTop.{u}.ι := by
  intro A _ q hq
  let : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop.{u}
  let X : A → (LTop.{u} : SSet.{u + 2}) _⦋0⦌ := fun a ↦
    SSet.yonedaEquiv (discreteNerveVertex A a ≫ simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q)
  have hBaseEq : simplicialLeftConeDiagram.app (nerve (Discrete A)) ≫ q = discreteDiagram X := by
    apply (cancel_epi (discreteNerveIsoCoproduct A).inv).1
    apply Sigma.hom_ext; intro a
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc (Sigma.ι _ a),
      discreteNerveIsoCoproduct_inv_comp_ι, discreteNerveVertex_comp_discreteDiagram]
    dsimp only [X]
    rw [Category.assoc, Equiv.symm_apply_apply]
  obtain ⟨q₁, hBase₁, hLim₁, hLim₁Iota⟩ := exists_preserved_smallProduct_LTop A X
  exact isLimitDiagram_postcomp_of_exists_preserved_limit LTop.{u}.ι
    (hBase₁.trans hBaseEq.symm) hLim₁ hq hLim₁Iota

end

end HigherToposTheory
