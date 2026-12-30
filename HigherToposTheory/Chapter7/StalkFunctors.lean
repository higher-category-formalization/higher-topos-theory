module

public import HigherToposTheory.Chapter1.InfinityCategoryOfSpaces
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
public import HigherToposTheory.Chapter7.SheafStalks
public import HigherToposTheory.Chapter7.SkyscraperSheaves

import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter7.AdjunctionRestriction
import HigherToposTheory.Chapter7.EvaluationAtTop
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.DirectImageStalks
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.MonotoneCollage
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Stalk functors of sheaves of spaces and their right adjoints

Let `x` be a point of a small topological space `X`. We construct a left exact functor
`x^* : Shv(X) ⟶ 𝒮` whose value on a morphism `f : F ⟶ G` is the map of the colimits of `F(V)` and
`G(V)` over the open neighbourhoods `V` of `x`, and its right adjoint, the skyscraper sheaf functor
(`exists_stalkFunctor`).

## Construction

The map `V ↦ (x ∈ V)` is a monotone map `m` from the open subsets of `X` to the propositions. The
left Kan extension along `m` of a presheaf `F` has the stalk of `F` as its value at `True`, and it
is left exact because the neighbourhoods of `x` are directed (`Chapter7/MonotoneCollage.lean`). It
is left adjoint to the precomposition with `m`. The evaluation at `True` is left adjoint to a
functor `A ↦ R(A)`, where `R(A)` has the value `A` at `True` and a contractible value at `False`
(`Chapter7/EvaluationAtTop.lean`). The composite of the right adjoints takes values in sheaves, and
so the adjunction restricts to `Shv(X)`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open HigherToposTheory.FunctorFilteredColimits HigherToposTheory.MonotoneCollage
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type (u + 1)} [TopologicalSpace X]

/-- The presheaf with the value `F(⊤)` on the open neighbourhoods of `x` and the value `F(⊥)` on the
other open subsets is a sheaf if `F(⊥)` is contractible. -/
theorem isSheaf_nerveMap_memOrderHom (x : X) {C : SSet.{u + 1}} [C.Quasicategory]
    (F : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ C)
    (hF : ∀ p : ULift.{u + 1} Prop, p ≠ ⊤ → IsFinal C (F.app (op ⦋0⦌) (posetOpVertex p))) :
    IsSheaf (nerveMap (memOrderHom x).monotone.functor.op ≫ F) := by
  intro U S hS
  by_cases hx : x ∈ U
  · refine isLimitDiagram_posetCone_of_monotone (memOrderHom x) F ?_ ?_
    · intro b _
      obtain ⟨V, hV, hxV⟩ := Set.mem_iUnion₂.1 (hS.2.2 hx)
      exact ⟨V, hS.2.1 V hV, hV, fun _ ↦ hxV⟩
    · intro b _ V₁ _ V₂ _ h₁ _ hb₁ hb₂
      exact ⟨V₁ ⊓ V₂, inf_le_left, inf_le_right, hS.1 inf_le_left h₁, fun h ↦ ⟨hb₁ h, hb₂ h⟩⟩
  · refine isLimitDiagram_posetCone_of_isFinal _ _ fun V hV ↦ ?_
    have h : (nerveMap (memOrderHom x).monotone.functor.op ≫ F).app (op ⦋0⦌) (posetOpVertex V) =
        F.app (op ⦋0⦌) (posetOpVertex (memOrderHom x V)) :=
      congrArg (F.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
    exact h ▸ hF _ fun h ↦ hx (hV ((congrArg ULift.down h).mpr trivial))

/-! ### The cone of the open neighbourhoods -/

private def memIso (x : X) : nerve {V : Opens X // x ∈ V}ᵒᵖ ≅
    nerve (posetSubAbove (IsSource (memOrderHom x)) (target ⊤))ᵒᵖ :=
  nerveOpOrderIso
    { toFun V := ⟨source V.1, fun _ ↦ V.2, V.1, rfl⟩
      invFun z := ⟨z.2.2.choose, by
        have h := z.2.1
        rw [← z.2.2.choose_spec] at h
        exact h trivial⟩
      left_inv V := by
        have h : ∃ q, source q = (source V.1 : MonotoneCollage (memOrderHom x)) := ⟨V.1, rfl⟩
        have := h.choose_spec
        injection this with this
        exact Subtype.ext this
      right_inv z := Subtype.ext z.2.2.choose_spec
      map_rel_iff' := Iff.rfl }

private def markCone (x : X) :
    simplicialRightCone (nerve (posetSubAbove (IsSource (memOrderHom x)) (target ⊤))ᵒᵖ) ⟶
      nerve (MonotoneCollage (memOrderHom x))ᵒᵖ :=
  posetCocone (IsSource _) (target ⊤)

private def memCone (x : X) : simplicialRightCone (nerve {V : Opens X // x ∈ V}ᵒᵖ) ⟶
    nerve (MonotoneCollage (memOrderHom x))ᵒᵖ :=
  simplicialRightConeFunctor.map (memIso x).hom ≫ markCone x

private theorem memCone_base (x : X) :
    simplicialRightConeDiagram.app _ ≫ memCone x =
      openNhdsNerve x ≫ nerveMap (sourceOrderHom (memOrderHom x)).monotone.functor.op := by
  rw [memCone, ← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
  exact (congrArg ((memIso x).hom ≫ ·) (posetCocone_inl _ _)).trans rfl

private theorem memCone_vertex (x : X) :
    (memCone x).app (op ⦋0⦌) (simplicialRightConeVertex _) = posetOpVertex (target ⊤) := by
  have h : (memCone x).app (op ⦋0⦌) (simplicialRightConeVertex _) =
      (markCone x).app (op ⦋0⦌)
        ((simplicialRightConeFunctor.map (memIso x).hom).app (op ⦋0⦌)
          (simplicialRightConeVertex _)) := rfl
  rw [h, simplicialRightConeVertex_map]
  exact (SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv
    (posetCocone_inr _ _)).trans (SSet.yonedaEquiv_const _))

private theorem isColimitDiagram_memCone (x : X)
    (F : nerve (MonotoneCollage (memOrderHom x))ᵒᵖ ⟶ spaces.{u})
    (hF : IsColimitDiagram (posetCocone (IsSource (memOrderHom x)) (target ⊤) ≫ F)) :
    IsColimitDiagram (memCone x ≫ F) :=
  (isColimitDiagram_restrict_iff (isCofinal_of_isIso (memIso x).hom) (markCone x ≫ F)).1 hF

private theorem exists_isStalkTransformation_of_collage (x : X)
    {E : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶
      (ihom (nerve (MonotoneCollage (memOrderHom x))ᵒᵖ)).obj spaces.{u}}
    (hs : E ≫ (pre (nerveMap (sourceOrderHom (memOrderHom x)).monotone.functor.op)).app spaces.{u} =
      𝟙 _)
    (hc : ∀ v z, IsColimitDiagram (posetCocone (IsSource (memOrderHom x)) z ≫
      (functionSpaceVertexEquiv _ spaces.{u}).symm (E.app (op ⦋0⦌) v)))
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G) :
    ∃ Q, IsStalkTransformation f x Q ∧ transformationEdge Q (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm (f.map ((sheavesOfSpace X spaces.{u}).ι ≫ E ≫
        evalAtVertex (posetOpVertex (target ⊤)) spaces.{u})).edge := by
  let e := (f.map (sheavesOfSpace X spaces.{u}).ι).map E
  have hcol (y) : IsColimitDiagram (memCone x ≫ (functionSpaceVertexEquiv _ spaces.{u}).symm
      (E.app (op ⦋0⦌) y)) :=
    isColimitDiagram_memCone x _ (hc y (target ⊤))
  refine ⟨memCone x ▷ (Δ[1] : SSet.{u + 1}) ≫ edgeTransformation e, ⟨?_, ?_, ?_⟩, ?_⟩
  · have h : nerveMap (sourceOrderHom (memOrderHom x)).monotone.functor.op ▷ (Δ[1] : SSet.{u + 1}) ≫
        edgeTransformation e = sheafTransformation f := by
      rw [whiskerRight_edgeTransformation, sheafTransformation, edgeTransformation,
        SSet.yonedaEquiv_symm_comp]
      refine congrArg (fun z ↦ uncurry (SSet.yonedaEquiv.symm z)) ?_
      exact congrArg (fun k : (ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u} ⟶ _ ↦
        k.app (op ⦋1⦌) ((sheavesOfSpace X spaces.{u}).ι.app _ f.edge)) hs
    rw [← Category.assoc, ← comp_whiskerRight, memCone_base, comp_whiskerRight, Category.assoc, h]
  · have h := hcol ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) F)
    rw [← ι₀_edgeTransformation e] at h
    exact h
  · have h := hcol ((sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) G)
    rw [← ι₁_edgeTransformation e] at h
    exact h
  · rw [transformationEdge, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight,
      SSet.const_comp, memCone_vertex]
    refine (transformationEdge_edgeTransformation e _).trans rfl

/-! ### The stalk functor -/

/-- Sheaves whose diagrams are equivalent are equivalent. -/
private theorem nonempty_iso_of_iso_ι {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {a b : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}) _⦋0⦌}
    (ha : a = (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) F)
    (hb : b = (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) G)
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) :
    Nonempty (HomotopyCategory.mk F ≅ HomotopyCategory.mk G) := by
  subst ha hb
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  exact ⟨ff.preimageIso (X := HomotopyCategory.mk F) (Y := HomotopyCategory.mk G) i⟩

/-- **Stalk functors.** Let `x` be a point of a small topological space `X`. There are a left exact
functor `S : Shv(X) ⟶ 𝒮` and a right adjoint `R` of `S` such that
* `S` is the stalk at `x`: for every morphism `f : F ⟶ G` of sheaves, `S(f)` is the map of the
  colimits of `F(V)` and `G(V)` over the open neighbourhoods `V` of `x` which is induced by `f`;
* `R` is the skyscraper sheaf functor: the sheaf `R(A)` is the composite of `V ↦ (x ∈ V)` with a
  presheaf on the ordered set of propositions, which has the value `A` at `True` and a contractible
  value at `False`;
* up to equivalence, `R(A)` is the only such sheaf. -/
theorem exists_stalkFunctor [Small.{u} X] (x : X) :
    ∃ (S : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u})
      (R : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1})),
      IsQuasicategoryLeftAdjoint S R ∧ IsLeftExact S ∧
      (∀ {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌} (f : Edge F G),
        ∃ Q, IsStalkTransformation f x Q ∧ transformationEdge Q (simplicialRightConeVertex _) =
          SSet.yonedaEquiv.symm (f.map S).edge) ∧
      (∀ A : spaces.{u} _⦋0⦌, ∃ P : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u},
        sheafDiagram (R.app (op ⦋0⦌) A) = nerveMap (memOrderHom x).monotone.functor.op ≫ P ∧
          P.app (op ⦋0⦌) (posetOpVertex ⊤) = A ∧
          ∀ p, p ≠ ⊤ → IsFinal spaces.{u} (P.app (op ⦋0⦌) (posetOpVertex p))) ∧
      ∀ (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
        (P : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u}),
        sheafDiagram F = nerveMap (memOrderHom x).monotone.functor.op ≫ P →
        (∀ p, p ≠ ⊤ → IsFinal spaces.{u} (P.app (op ⦋0⦌) (posetOpVertex p))) →
        Nonempty (HomotopyCategory.mk F ≅
          HomotopyCategory.mk (R.app (op ⦋0⦌) (P.app (op ⦋0⦌) (posetOpVertex ⊤)))) := by
  have : Small.{u} (Opens X) :=
    small_of_injective (β := Set X) (f := fun U ↦ (U : Set X)) SetLike.coe_injective
  let m := memOrderHom x
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (ULift.{u + 1} Prop)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨E, hE, hlex, hs, hc⟩ := exists_leftAdjoint_collage m (fun p ↦ ⟨⊤, fun _ ↦ trivial⟩)
    fun p U V hU hV ↦ ⟨U ⊓ V, inf_le_left, inf_le_right, fun h ↦ ⟨hU h, hV h⟩⟩
  obtain ⟨R₀, hR₀, hev, hfin⟩ := exists_rightAdjoint_evalAtVertex_top (P := ULift.{u + 1} Prop)
  let r := (pre (nerveMap m.monotone.functor.op)).app spaces.{u}
  have hR (A : spaces.{u} _⦋0⦌) : ∃ P : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u},
      (R₀ ≫ r).app (op ⦋0⦌) A = functionSpaceVertexEquiv _ _ (nerveMap m.monotone.functor.op ≫ P) ∧
        P.app (op ⦋0⦌) (posetOpVertex ⊤) = A ∧
        ∀ p, p ≠ ⊤ → IsFinal spaces.{u} (P.app (op ⦋0⦌) (posetOpVertex p)) := by
    refine ⟨(functionSpaceVertexEquiv _ _).symm (R₀.app (op ⦋0⦌) A), ?_, ?_, hfin A⟩
    · refine Eq.trans ?_ (functionSpaceVertexEquiv_pre _ _)
      exact congrArg (r.app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm
    · exact (evalAtVertex_app_zero _ _).symm.trans
        (ConcreteCategory.congr_hom (congr_app hev (op ⦋0⦌)) A)
  let R : spaces.{u} ⟶ (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) :=
    Subcomplex.lift (R₀ ≫ r) (range_le_fullSubcategory_of_vertices _ _ fun A ↦ by
      obtain ⟨P, hP, -, hP'⟩ := hR A
      rw [hP]
      exact (mem_sheavesOfSpace_vertex _).2 (isSheaf_nerveMap_memOrderHom x P hP') |>
        (mem_fullSubcategory_obj_zero _ _).1)
  have hRι : R ≫ (sheavesOfSpace X spaces.{u}).ι = R₀ ≫ r := Subcomplex.lift_ι _ _
  let L := (E ≫ (pre (nerveMap (targetHom m).monotone.functor.op)).app spaces.{u}) ≫
    evalAtVertex (posetOpVertex ⊤) spaces.{u}
  have hL : L = E ≫ evalAtVertex (posetOpVertex (target ⊤)) spaces.{u} := by
    refine (Category.assoc _ _ _).trans (congrArg (E ≫ ·) ?_)
    rw [evalAtVertex_pre]
    exact congrArg (fun v ↦ evalAtVertex v spaces.{u}) (ComposableArrows.ext₀ rfl)
  have hadj : IsQuasicategoryLeftAdjoint L (R ≫ (sheavesOfSpace X spaces.{u}).ι) := by
    rw [hRι]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hE hR₀
  refine ⟨(sheavesOfSpace X spaces.{u}).ι ≫ L, R, hadj.restrict, ?_, ?_, ?_, fun F P hF hP ↦ ?_⟩
  · refine IsKappaLeftExact.comp (isLeftExact_sheavesOfSpace_ι X admitsFiniteColimits_op_spaces)
      (IsKappaLeftExact.comp hlex ?_)
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteLimits_functor _ _ admitsFiniteColimits_op_spaces) _).2 fun K _ t ht ↦
        (isLimitDiagram_functor_iff t fun a ↦ (exists_limitDiagram_spaces _).imp
          fun _ h ↦ ⟨h.1, h.2.2⟩).1 ht _
  · intro F G f
    rw [hL]
    exact exists_isStalkTransformation_of_collage x hs hc f
  · intro A
    obtain ⟨P, hP, hP'⟩ := hR A
    refine ⟨P, ?_, hP'⟩
    have h := ConcreteCategory.congr_hom (congr_app hRι (op ⦋0⦌)) A
    exact (functionSpaceVertexEquiv _ _).symm_apply_eq.2 (h.trans hP)
  · obtain ⟨i⟩ := nonempty_iso_rightAdjoint_evalAtVertex_top hR₀ hev hfin P hP
    refine nonempty_iso_of_iso_ι ?_ ?_ ((mapHomotopyCategory r).mapIso i)
    · refine (functionSpaceVertexEquiv_pre _ _).trans ?_
      exact (congrArg (functionSpaceVertexEquiv _ _) hF).symm.trans (Equiv.apply_symm_apply _ _)
    · exact (ConcreteCategory.congr_hom (congr_app hRι (op ⦋0⦌)) _).symm

end

end HigherToposTheory
