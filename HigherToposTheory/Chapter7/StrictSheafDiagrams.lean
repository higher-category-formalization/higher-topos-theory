module

public import HigherToposTheory.Chapter4.StrictFilteredRightCones
public import HigherToposTheory.Chapter5.StrictArrowDiagrams
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.StrictCompactOpenSheaves

import HigherToposTheory.Chapter4.PointedColimitSectionCriterion
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter4.FilteredPointedRightCones
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.CoherentGlobalSections
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves

/-!
# Strict diagrams of sheaves on a coherent space

Let `X` be a coherent space and let `H` be a functor from the product of the opposite of the compact
open subsets of `X` and a small category `C` to Kan complexes. If all the presheaves `H(-, c)`
satisfy the two conditions of
[HTT Theorem 7.3.5.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=796), then `H` gives a
diagram in `Shv(X)` which is indexed by `C` and has the sections `H(U, c)` over the compact open
subsets `U` (`exists_sheavesOfSpace_diagram_of_strict`).

If `C` is the right cone on a filtered category and `H(U, -)` is a colimit cocone of simplicial sets
for every `U`, then we obtain a colimit cone in `Shv(X)`
(`exists_isColimitDiagram_sheavesOfSpace_of_strict`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories (mono_rightConeInclusion)
open scoped Simplicial CategoryTheory.Join CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {X : Type u} [TopologicalSpace X] {C : Type u} [SmallCategory C]

private theorem liftedNerveVertex_surjective
    (x : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) _⦋0⦌) :
    ∃ c, x = liftedNerveVertex c :=
  ⟨nerveEquiv x.down, congrArg ULift.up (nerveEquiv.symm_apply_apply x.down).symm⟩

/-- The product of the two indexing nerves, in the larger universe. -/
private def pairing {P : Type (u + 1)} [PartialOrder P] {B : Type u} [PartialOrder B] (φ : P ≃o B)
    (C : Type u) [SmallCategory C] : nerve Pᵒᵖ ⊗ (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Bᵒᵖ × C)) where
  app _ := ↾fun x ↦ ULift.up (Functor.prod' (x.1 ⋙ φ.monotone.functor.op) x.2.down)
  naturality _ _ _ := rfl

variable (H : (CompactOpen X)ᵒᵖ × C ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)

private def strictDiagram : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶
    (ihom (nerve (CompactOpen (ULift.{u + 1} X))ᵒᵖ)).obj spaces.{u} :=
  curry (pairing (compactOpenLiftIso X) C ≫ strictKanDiagramNerve H hH)

private theorem strictDiagram_vertex (c : C) :
    (functionSpaceVertexEquiv _ _).symm ((strictDiagram H hH).app (op ⦋0⦌) (liftedNerveVertex c)) =
      strictPresheafDiagram (compactOpenLiftIso X) (Prod.sectL _ c ⋙ H) (fun _ ↦ hH _) := by
  have h : lift (𝟙 (nerve (CompactOpen (ULift.{u + 1} X))ᵒᵖ)) (SSet.const (liftedNerveVertex c)) ≫
      pairing (compactOpenLiftIso X) C = (nerveOpLiftIso (compactOpenLiftIso X)).hom ≫
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (Prod.sectL _ c)) := by
    ext n x
    exact congrArg ULift.up (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      Prod.ext ((Category.id_comp _).trans (Category.comp_id _)).symm
        ((Category.id_comp _).trans (Category.id_comp _)).symm)
  rw [strictDiagram, curry_vertex, ← Category.assoc, h, Category.assoc,
    strictKanDiagramNerve_restrict]
  rfl

private theorem strictDiagram_evalAtVertex (U : CompactOpen (ULift.{u + 1} X)) :
    strictDiagram H hH ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      strictKanDiagramNerve (Prod.sectR (op (compactOpenLiftIso X U)) C ⋙ H) fun _ ↦ hH _ := by
  have h : lift (SSet.const (posetOpVertex U)) (𝟙 ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C))) ≫
      pairing (compactOpenLiftIso X) C = (SSet.uliftFunctor.{u + 1, u}).map
        (nerveMap (Prod.sectR (op (compactOpenLiftIso X U)) C)) := by
    ext n x
    exact congrArg ULift.up (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      Prod.ext (Subsingleton.elim _ _) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [comp_evalAtVertex, strictDiagram, uncurry_curry, ← Category.assoc, h,
    strictKanDiagramNerve_restrict]

/-- The restriction of a sheaf to the compact open subsets. -/
theorem coherentSheafRestriction_val {Y : Type u} [TopologicalSpace Y] [PrespectralSpace Y]
    [QuasiSeparatedSpace Y] {S : SSet.{u}} [S.Quasicategory]
    (F : (sheavesOfSpace Y S : SSet.{u}) _⦋0⦌) :
    ((coherentSheafRestriction Y S).app (op ⦋0⦌) F).val =
      functionSpaceVertexEquiv _ _ (compactOpensInclusion _ ≫ sheafDiagram F) := by
  have h₁ := ConcreteCategory.congr_hom
    (congr_app (coherentSheafRestriction_ι Y S) (op ⦋0⦌)) F
  have h₂ : functionSpaceVertexEquiv _ S (sheafDiagram F) = F.val := Equiv.apply_symm_apply _ _
  rw [← functionSpaceVertexEquiv_pre, h₂]
  exact h₁

/-- **Strict diagrams of sheaves.** Let `X` be a space whose compact open subsets form a basis and
are stable under binary intersections, let `C` be a small category, and let `H` be a functor from
the product of the opposite of the compact open subsets of `X` and `C` to Kan complexes. Suppose
that `H(-, c)` satisfies the two conditions of HTT Theorem 7.3.5.2 for all `c`. Then there is a
diagram of sheaves of spaces on `X`, indexed by `C`, with the sections `H(U, c)` over the compact
open subsets `U`. -/
theorem exists_sheavesOfSpace_diagram_of_strict [PrespectralSpace (ULift.{u + 1} X)]
    [QuasiSeparatedSpace (ULift.{u + 1} X)]
    (h : ∀ c, IsCompactOpenSheaf (strictPresheafDiagram (compactOpenLiftIso X)
      (Prod.sectL _ c ⋙ H) fun _ ↦ hH _)) :
    ∃ D : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}),
      (∀ c, compactOpensInclusion _ ≫ sheafDiagram (D.app (op ⦋0⦌) (liftedNerveVertex c)) =
        strictPresheafDiagram (compactOpenLiftIso X) (Prod.sectL _ c ⋙ H) fun _ ↦ hH _) ∧
      ∀ U : CompactOpen (ULift.{u + 1} X), D ≫ sheafEvaluation spaces.{u} U.1 =
        strictKanDiagramNerve (Prod.sectR (op (compactOpenLiftIso X U)) C ⋙ H) fun _ ↦ hH _ := by
  let Y := ULift.{u + 1} X
  let r := coherentSheafRestriction Y spaces.{u}
  have hr : r ≫ (compactOpenSheaves Y spaces.{u}).ι = compactValues Y :=
    coherentSheafRestriction_ι Y spaces.{u}
  let d := strictDiagram H hH
  have hd (c : C) := strictDiagram_vertex H hH c
  obtain ⟨d', hd'⟩ : ∃ d' : (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶
      (compactOpenSheaves Y spaces.{u} : SSet.{u + 1}),
      d' ≫ (compactOpenSheaves Y spaces.{u}).ι = d :=
    ⟨Subcomplex.lift d (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      obtain ⟨c, rfl⟩ := liftedNerveVertex_surjective x
      have h' := (mem_compactOpenSheaves_vertex _).2 (h c)
      rw [← hd c, Equiv.apply_symm_apply] at h'
      exact (mem_fullSubcategory_obj_zero _ _).1 h'), Subcomplex.lift_ι _ _⟩
  have hTriv := trivialKanFibrations_coherentSheafRestriction Y spaces.{u} exists_compactOpenLimit
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  let i : (⊥_ SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) := initial.to _
  have hsq : CommSq (initial.to _) i r d' := ⟨initialIsInitial.hom_ext _ _⟩
  have : HasLiftingProperty i r := hTriv i (inferInstanceAs (Mono i))
  obtain ⟨l, hl⟩ : ∃ l, l ≫ r = d' := ⟨hsq.lift, hsq.fac_right⟩
  have hval : l ≫ compactValues Y = d := by
    rw [← hr, ← Category.assoc, hl, hd']
  refine ⟨l, fun c ↦ ?_, fun U ↦ ?_⟩
  · rw [← hd c]
    apply (functionSpaceVertexEquiv _ _).injective
    rw [Equiv.apply_symm_apply, ← coherentSheafRestriction_val]
    have h₁ := ConcreteCategory.congr_hom (congr_app hl (op ⦋0⦌)) (liftedNerveVertex c)
    have h₂ := ConcreteCategory.congr_hom (congr_app hd' (op ⦋0⦌)) (liftedNerveVertex c)
    exact (congrArg Subtype.val h₁).trans h₂
  · rw [← strictDiagram_evalAtVertex, ← compactValues_evalAtVertex, ← Category.assoc, hval]

/-! ### Colimit cones -/

/-- The apex of the right cone as a cocone on the inclusion of the original category. -/
@[expose] def rightConeCocone (C : Type u) [SmallCategory C] :
    Cocone (OrdinaryRightCone.incl C) where
  pt := OrdinaryRightCone.apex C
  ι := { app := fun a ↦ Join.edge a (ULift.up 0) }

/-- Every functor on the right cone is the extension of its cocone. -/
private theorem coconeExtendToRightCone_mapCocone (G : OrdinaryRightCone C ⥤ SSet.{u}) :
    coconeExtendToRightCone (G.mapCocone (rightConeCocone C)) = G := by
  refine CategoryTheory.Functor.ext (fun a ↦ ?_) fun a b f ↦ ?_
  · rcases a with a | ⟨⟨a, ha⟩⟩
    · rfl
    · obtain rfl : a = 0 := by lia
      rfl
  · rcases a with a | ⟨⟨a, ha⟩⟩ <;> rcases b with b | ⟨⟨b, hb⟩⟩
    · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
    · obtain rfl : b = 0 := by lia
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact congrArg G.map ((OrdinaryRightCone.apexIsTerminal C).hom_ext _ _)
    · exact (Join.false_of_right_to_left f).elim
    · obtain rfl : a = 0 := by lia
      obtain rfl : b = 0 := by lia
      refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
      exact (G.map_id _).symm.trans
        (congrArg G.map ((OrdinaryRightCone.apexIsTerminal C).hom_ext _ _))

/-- **Strict filtered colimits of sheaves.** Let `X` be a space whose compact open subsets form a
basis and are stable under binary intersections, let `N` be a small filtered category, and let `H`
be a functor from the product of the opposite of the compact open subsets of `X` and the right cone
on `N` to Kan complexes. Suppose that all `H(-, c)` satisfy the two conditions of HTT Theorem
7.3.5.2, and that the cocone `H(U, -)` of simplicial sets is a colimit for every `U`. Then there is
a colimit cone of sheaves of spaces on `X` with the sections `H(U, c)` over the compact open
subsets `U`. -/
theorem exists_isColimitDiagram_sheavesOfSpace_of_strict [PrespectralSpace (ULift.{u + 1} X)]
    [QuasiSeparatedSpace (ULift.{u + 1} X)] {N : Type u} [SmallCategory N]
    [CategoryTheory.IsFiltered N]
    (hN : IsKappaFiltered ((SSet.uliftFunctor.{u + 1, u}).obj (nerve N)) Cardinal.aleph0.{u})
    (H : (CompactOpen X)ᵒᵖ × OrdinaryRightCone N ⥤ SSet.{u}) (hH : ∀ a, (H.obj a).KanComplex)
    (h : ∀ c, IsCompactOpenSheaf (strictPresheafDiagram (compactOpenLiftIso X)
      (Prod.sectL _ c ⋙ H) fun _ ↦ hH _))
    (hcolim : ∀ U : CompactOpen X, Nonempty (IsColimit
      ((Prod.sectR (op U) _ ⋙ H).mapCocone (rightConeCocone N)))) :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve N)) ⟶
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}),
      IsColimitDiagram q ∧
      (∀ n : N, compactOpensInclusion _ ≫ sheafDiagram
          ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) (liftedNerveVertex n)) =
        strictPresheafDiagram (compactOpenLiftIso X)
          (Prod.sectL _ ((OrdinaryRightCone.incl N).obj n) ⋙ H) fun _ ↦ hH _) ∧
      compactOpensInclusion _ ≫ sheafDiagram (colimitConeApex q) =
        strictPresheafDiagram (compactOpenLiftIso X)
          (Prod.sectL _ (OrdinaryRightCone.apex N) ⋙ H) fun _ ↦ hH _ := by
  obtain ⟨D, hD, hev⟩ := exists_sheavesOfSpace_diagram_of_strict H hH h
  have : FunctorToTypes.Small.{u} ((SSet.uliftFunctor.{u + 1, u}).obj (nerve N)) :=
    fun _ ↦ inferInstanceAs (Small.{u} (ULift _))
  refine ⟨(liftedOrdinaryRightConeIso N).inv ≫ D, ?_, fun n ↦ ?_, ?_⟩
  · refine (hN.isColimitDiagram_sheavesOfSpace_iff _).2 fun U hU ↦ ?_
    let V : CompactOpen X := compactOpenLiftIso X ⟨U, hU⟩
    let G := Prod.sectR (op V) (OrdinaryRightCone N) ⋙ H
    let c := G.mapCocone (rightConeCocone N)
    obtain ⟨hc⟩ := hcolim V
    have h₁ := isColimitDiagram_strictKanCoconeNerve_of_geometric c (fun _ ↦ hH _) (hH _) (by
      have : IsIso (colimit.desc _ c) :=
        ((colimit.isColimit _).coconePointUniqueUpToIso hc).isIso_hom
      exact MorphismProperty.of_isIso _ _)
    refine Eq.mp (congrArg IsColimitDiagram ?_) h₁
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine congrArg ((liftedOrdinaryRightConeIso N).inv ≫ ·) (Eq.trans ?_ (hev ⟨U, hU⟩).symm)
    exact strictKanDiagramNerve_congr (coconeExtendToRightCone_mapCocone G) _ _
  · refine Eq.trans ?_ (hD ((OrdinaryRightCone.incl N).obj n))
    have h₁ : simplicialRightConeDiagram.app _ ≫ (liftedOrdinaryRightConeIso N).inv =
        (SSet.uliftFunctor.{u + 1, u}).map (nerveMap (OrdinaryRightCone.incl N)) := by
      rw [← liftedOrdinaryRightConeIso_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    refine congrArg (fun z ↦ compactOpensInclusion _ ≫ sheafDiagram z) ?_
    rw [← Category.assoc, h₁]
    refine congrArg (fun z ↦ D.app (op ⦋0⦌) (ULift.up z)) ?_
    exact ComposableArrows.ext₀ rfl
  · refine Eq.trans ?_ (hD (OrdinaryRightCone.apex N))
    refine congrArg (fun z ↦ compactOpensInclusion _ ≫ sheafDiagram z) ?_
    exact (SSet.yonedaEquiv_comp _ _).trans
      (congrArg (D.app (op ⦋0⦌)) liftedOrdinaryRightConeIso_apex)

end

end HigherToposTheory
