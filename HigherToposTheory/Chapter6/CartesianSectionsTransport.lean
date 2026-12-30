module

public import HigherToposTheory.Chapter6.ToposFibrations
public import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
public import HigherToposTheory.Chapter4.PointedMappingFiberComparison
public import HigherToposTheory.Chapter2.InitialSectionEvaluation
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import HigherToposTheory.Chapter4.PointwiseKanExtensionBoundary
import HigherToposTheory.Chapter6.UniversalColimitsClassification
import HigherToposTheory.Chapter3.LeftConeStrictificationModel

/-!
# Transport of Cartesian sections along isomorphisms and universe lifts

The ∞-category of Cartesian sections of a Cartesian fibration `p : X ⟶ S`
(`cartesianSections p`, the full subcategory of `Map_S(S, X)` used throughout HTT §3.3.3 and
§6.3.3) is functorial for isomorphisms over `S` and commutes with the universe lift of simplicial
sets. Both identifications are compatible with the evaluation functors at the vertices of `S`.

* `cartesianSectionsIsoOfIso`: an isomorphism `X ≅ X'` over `S` induces an isomorphism of the
  simplicial sets of Cartesian sections (`cartesianSectionsIsoOfIso_hom_comp_evaluation`).
* `cartesianSectionsULiftIso`: the Cartesian sections of the universe lift of `p` are the universe
  lift of the Cartesian sections of `p` (`cartesianSectionsULiftIso_hom_comp_evaluation`).

These are used to move HTT Propositions 6.3.3.5 and 6.3.3.8, proved for topos fibrations in
`SSet.{u + 1}`, to the Cartesian fibrations in `SSet.{u + 2}` produced by HTT Corollary 3.3.3.2
for diagrams in `Ĉat∞`, in the proof of HTT Theorem 6.3.3.1.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe w

namespace HigherToposTheory

noncomputable section

namespace CartesianSectionsTransport

open PointwiseKanExtension

/-! ### Isomorphisms over the base -/

section Iso

variable {X X' S : SSet.{w}} (p : X ⟶ S) (q : X' ⟶ S) (e : X ≅ X') (he : e.hom ≫ q = p)

/-- The vertex of the section space given by a vertex of a map into it is the restriction of its
family. -/
private theorem strictSectionVertexEquiv_val_eq {K Y : SSet.{w}} (r : Y ⟶ S)
    (f : K ⟶ sectionSpace r (𝟙 S)) (v : K _⦋0⦌) :
    (strictSectionVertexEquiv r (𝟙 S) (f.app (op ⦋0⦌) v)).val =
      lift (SSet.const v) (𝟙 S) ≫ (β_ K S).hom ≫ (sectionSpaceHomEquiv r (𝟙 S) K f).val := by
  rw [strictSectionVertexEquiv_parameter, sectionSpaceParameterFamily_eq]

private theorem inv_comp_eq (he : e.hom ≫ q = p) : e.inv ≫ p = q := by
  rw [← he, Iso.inv_hom_id_assoc]

private theorem family_postcompose {K : SSet.{w}} (f : K ⟶ sectionSpace p (𝟙 S)) :
    (sectionSpaceHomEquiv q (𝟙 S) K (f ≫ sectionSpacePostcompose p q e.hom he (𝟙 S))).val =
      (sectionSpaceHomEquiv p (𝟙 S) K f).val ≫ e.hom :=
  sectionSpaceHomEquiv_comp_postcompose p q e.hom he (𝟙 S) f

/-- Postcomposition with an isomorphism over the base sends Cartesian sections to Cartesian
sections. -/
private theorem range_le_cartesianSections_postcompose :
    Subcomplex.range ((cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S)) ≤
      cartesianSections q := by
  refine (range_le_cartesianSections_iff q _).2 fun v ε ↦ ?_
  have hv := (mem_cartesianSections_vertex p v.val).1 v.property ε
  have hpb : IsPullback e.inv q p (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [inv_comp_eq p q e he, Category.comp_id]⟩
  refine isCartesianEdge_of_isPullback hpb _ ?_
  have h1 := strictSectionVertexEquiv_val_eq q
    ((cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S)) v
  have h2 := strictSectionVertexEquiv_val_eq p (cartesianSections p).ι v
  rw [family_postcompose] at h1
  change IsCartesianEdge p (ε ≫ (strictSectionVertexEquiv q (𝟙 S)
    (((cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S)).app (op ⦋0⦌) v)).val
      ≫ e.inv)
  rw [h1]
  change IsCartesianEdge p (ε ≫ (strictSectionVertexEquiv p (𝟙 S)
    ((cartesianSections p).ι.app (op ⦋0⦌) v)).val) at hv
  rw [h2] at hv
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using hv

/-- The map of Cartesian sections induced by an isomorphism over the base. -/
def cartesianSectionsMapOfIso :
    (cartesianSections p : SSet.{w}) ⟶ (cartesianSections q : SSet.{w}) :=
  Subcomplex.lift _ (range_le_cartesianSections_postcompose p q e he)

@[reassoc (attr := simp)]
theorem cartesianSectionsMapOfIso_ι :
    cartesianSectionsMapOfIso p q e he ≫ (cartesianSections q).ι =
      (cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S) :=
  Subcomplex.lift_ι _ _

private theorem postcompose_comp_postcompose :
    sectionSpacePostcompose p q e.hom he (𝟙 S) ≫
        sectionSpacePostcompose q p e.inv (inv_comp_eq p q e he) (𝟙 S) = 𝟙 _ := by
  apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
  apply Subtype.ext
  rw [sectionSpaceHomEquiv_comp_postcompose, ← Category.id_comp
    (sectionSpacePostcompose p q e.hom he (𝟙 S)), sectionSpaceHomEquiv_comp_postcompose,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- **Cartesian sections along an isomorphism over the base.** An isomorphism `X ≅ X'` of
simplicial sets over `S` induces an isomorphism between the simplicial sets of Cartesian
sections. -/
def cartesianSectionsIsoOfIso :
    (cartesianSections p : SSet.{w}) ≅ (cartesianSections q : SSet.{w}) where
  hom := cartesianSectionsMapOfIso p q e he
  inv := cartesianSectionsMapOfIso q p e.symm (inv_comp_eq p q e he)
  hom_inv_id := by
    rw [← cancel_mono (cartesianSections p).ι, Category.assoc, cartesianSectionsMapOfIso_ι,
      cartesianSectionsMapOfIso_ι_assoc, Category.id_comp]
    exact (congrArg ((cartesianSections p).ι ≫ ·) (postcompose_comp_postcompose p q e he)).trans
      (Category.comp_id _)
  inv_hom_id := by
    rw [← cancel_mono (cartesianSections q).ι, Category.assoc, cartesianSectionsMapOfIso_ι,
      cartesianSectionsMapOfIso_ι_assoc, Category.id_comp]
    have h := postcompose_comp_postcompose q p e.symm (inv_comp_eq p q e he)
    exact (congrArg ((cartesianSections q).ι ≫ ·) h).trans (Category.comp_id _)

/-- The isomorphism of strict fibers induced by an isomorphism over the base. -/
def strictFiberIsoOfIso (s : S _⦋0⦌) :
    pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s) ≅
      pullback q (SSet.const (X := (Δ[0] : SSet.{w})) s) where
  hom := pullback.map _ _ _ _ e.hom (𝟙 _) (𝟙 _) (by rw [he, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  inv := pullback.map _ _ _ _ e.inv (𝟙 _) (𝟙 _) (by rw [inv_comp_eq p q e he, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

/-- The isomorphism of Cartesian sections is compatible with evaluation at every vertex. -/
theorem cartesianSectionsIsoOfIso_hom_comp_evaluation (s : S _⦋0⦌) :
    (cartesianSectionsIsoOfIso p q e he).hom ≫ cartesianSectionsEvaluation q s =
      cartesianSectionsEvaluation p s ≫ (strictFiberIsoOfIso p q e he s).hom := by
  apply pullback.hom_ext
  · have h1 : (strictFiberIsoOfIso p q e he s).hom ≫ pullback.fst q (SSet.const s) =
        pullback.fst p (SSet.const s) ≫ e.hom := pullback.lift_fst _ _ _
    have h2 : (cartesianSectionsIsoOfIso p q e he).hom ≫ (cartesianSections q).ι =
        (cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S) :=
      cartesianSectionsMapOfIso_ι p q e he
    simp only [cartesianSectionsEvaluation, Category.assoc, h1]
    rw [comp_strictFiberSectionEvaluation_fst_assoc, ← Category.assoc _ (cartesianSections q).ι,
      h2, comp_strictFiberSectionEvaluation_fst q s
        ((cartesianSections p).ι ≫ sectionSpacePostcompose p q e.hom he (𝟙 S)),
      sectionSpaceHomEquiv_comp_postcompose,
      ← Category.id_comp (cartesianSections p).ι, sectionSpaceHomEquiv_comp_parameter]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end Iso

/-! ### The universe lift -/

section ULift

private theorem uncurry_map_comparison {Y Z T : SSet.{w}} (a : T ⟶ (ihom Y).obj Z) :
    uncurry ((SSet.uliftFunctor.{w + 1, w}).map a ≫ simplicialULiftExpComparison.{w, w + 1} Y Z) =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{w + 1, w} Y T ≫
        (SSet.uliftFunctor.{w + 1, w}).map (uncurry a) := by
  rw [uncurry_natural_left, simplicialULiftExpComparison, uncurry_curry,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← Functor.map_comp, ← uncurry_eq]

private theorem liftExp_post {B Y Z : SSet.{w}} (p : Y ⟶ Z) :
    (SSet.uliftFunctor.{w + 1, w}).map ((ihom B).map p) ≫
        simplicialULiftExpComparison.{w, w + 1} B Z =
      simplicialULiftExpComparison.{w, w + 1} B Y ≫
        (ihom ((SSet.uliftFunctor.{w + 1, w}).obj B)).map
          ((SSet.uliftFunctor.{w + 1, w}).map p) := by
  apply uncurry_injective
  rw [uncurry_map_comparison, uncurry_natural_right,
    simplicialULiftExpComparison, uncurry_curry, Category.assoc, ← Functor.map_comp]
  congr 2

private theorem liftExp_point (S : SSet.{w}) :
    (SSet.uliftFunctor.{w + 1, w}).map (functionSpaceDiagramPoint (𝟙 S)) ≫
        simplicialULiftExpComparison.{w, w + 1} S S =
      (uliftStdIso.{w, w + 1} ⦋0⦌).hom ≫
        functionSpaceDiagramPoint (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S)) := by
  have uncurryPoint {D T : SSet.{w + 1}} (b : D ⟶ T) :
      uncurry (functionSpaceDiagramPoint b) = CartesianMonoidalCategory.fst D (Δ[0]) ≫ b := by
    simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w + 1}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      using uncurry_functionSpaceDiagramPoint b (Δ[0])
  have h : uncurry (functionSpaceDiagramPoint (𝟙 S)) =
      CartesianMonoidalCategory.fst S (Δ[0]) ≫ 𝟙 S := by
    simpa only [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{w}) ⟶ Δ[0]) =
      𝟙 _ from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
      using uncurry_functionSpaceDiagramPoint (𝟙 S) (Δ[0])
  apply uncurry_injective
  rw [uncurry_map_comparison, uncurry_natural_left, uncurryPoint, h, Category.comp_id,
    Category.comp_id, Functor.Monoidal.μ_fst, CartesianMonoidalCategory.whiskerLeft_fst]

private theorem liftSectionPullback {S X : SSet.{w}} (p : X ⟶ S) :
    IsPullback
      ((SSet.uliftFunctor.{w + 1, w}).map
          (pullback.fst ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S))) ≫
        simplicialULiftExpComparison.{w, w + 1} S X)
      ((SSet.uliftFunctor.{w + 1, w}).map
          (pullback.snd ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S))) ≫
        (uliftStdIso.{w, w + 1} ⦋0⦌).hom)
      ((ihom ((SSet.uliftFunctor.{w + 1, w}).obj S)).map ((SSet.uliftFunctor.{w + 1, w}).map p))
      (functionSpaceDiagramPoint (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S))) := by
  have := isIso_simplicialULiftExpComparison.{w, w + 1} S X
  have := isIso_simplicialULiftExpComparison.{w, w + 1} S S
  let : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{w + 1, w} := by
    unfold SSet.uliftFunctor
    infer_instance
  exact ((IsPullback.of_hasPullback ((ihom S).map p) (functionSpaceDiagramPoint (𝟙 S))).map
    SSet.uliftFunctor.{w + 1, w}).of_iso (Iso.refl _) (asIso (simplicialULiftExpComparison S X))
    (uliftStdIso ⦋0⦌)
    (asIso (simplicialULiftExpComparison S S)) (by simp) (by simp) (liftExp_post p)
    (liftExp_point S)

/-- The universe lift of the section space of `p` is the section space of the universe lift of
`p`. -/
def sectionSpaceULiftIso {S X : SSet.{w}} (p : X ⟶ S) :
    (SSet.uliftFunctor.{w + 1, w}).obj (sectionSpace p (𝟙 S)) ≅
      sectionSpace ((SSet.uliftFunctor.{w + 1, w}).map p)
        (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S)) :=
  (liftSectionPullback p).isoPullback

/-- The family of sections given by the universe lift of a map into the section space. -/
theorem sectionSpaceHomEquiv_uliftMap {S X K : SSet.{w}} (p : X ⟶ S)
    (h : K ⟶ sectionSpace p (𝟙 S)) :
    (sectionSpaceHomEquiv ((SSet.uliftFunctor.{w + 1, w}).map p)
        (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S)) ((SSet.uliftFunctor.{w + 1, w}).obj K)
        ((SSet.uliftFunctor.{w + 1, w}).map h ≫ (sectionSpaceULiftIso p).hom)).val =
      Functor.LaxMonoidal.μ SSet.uliftFunctor.{w + 1, w} S K ≫
        (SSet.uliftFunctor.{w + 1, w}).map (sectionSpaceHomEquiv p (𝟙 S) K h).val := by
  change uncurry (((SSet.uliftFunctor.{w + 1, w}).map h ≫ (sectionSpaceULiftIso p).hom) ≫
      pullback.fst _ _) =
    _ ≫ (SSet.uliftFunctor.{w + 1, w}).map (uncurry (h ≫ pullback.fst _ _))
  rw [Category.assoc, sectionSpaceULiftIso, IsPullback.isoPullback_hom_fst, ← Category.assoc,
    ← Functor.map_comp, uncurry_map_comparison]

/-- Lifting a map into a binary product. -/
private theorem lift_map_comp_μ {A B C : SSet.{w}} (a : C ⟶ A) (b : C ⟶ B) :
    lift ((SSet.uliftFunctor.{w + 1, w}).map a) ((SSet.uliftFunctor.{w + 1, w}).map b) ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{w + 1, w} A B =
      (SSet.uliftFunctor.{w + 1, w}).map (lift a b) := by
  rw [← cancel_mono (Functor.OplaxMonoidal.δ SSet.uliftFunctor.{w + 1, w} A B), Category.assoc,
    Functor.Monoidal.μ_δ, Category.comp_id]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Functor.OplaxMonoidal.δ_fst, lift_fst, ← Functor.map_comp, lift_fst]
  · rw [Category.assoc, Functor.OplaxMonoidal.δ_snd, lift_snd, ← Functor.map_comp, lift_snd]

private theorem map_const {A B : SSet.{w}} (b : B _⦋0⦌) :
    (SSet.uliftFunctor.{w + 1, w}).map (SSet.const (X := A) b) =
      SSet.const (X := (SSet.uliftFunctor.{w + 1, w}).obj A) (ULift.up b) := rfl

/-- The vertex of the section space of the lifted fibration given by a lifted vertex is the lift of
the original section. -/
private theorem strictSectionVertexEquiv_uliftIso {S X : SSet.{w}} (p : X ⟶ S)
    (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    (strictSectionVertexEquiv ((SSet.uliftFunctor.{w + 1, w}).map p)
        (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S))
        ((sectionSpaceULiftIso p).hom.app (op ⦋0⦌) (ULift.up x))).val =
      (SSet.uliftFunctor.{w + 1, w}).map (strictSectionVertexEquiv p (𝟙 S) x).val := by
  let f : (Δ[0] : SSet.{w}) ⟶ sectionSpace p (𝟙 S) := SSet.yonedaEquiv.symm x
  let v : (Δ[0] : SSet.{w}) _⦋0⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hx : f.app (op ⦋0⦌) v = x := SSet.yonedaEquiv.apply_symm_apply x
  have h1 := strictSectionVertexEquiv_val_eq p f v
  have h2 := strictSectionVertexEquiv_val_eq ((SSet.uliftFunctor.{w + 1, w}).map p)
    ((SSet.uliftFunctor.{w + 1, w}).map f ≫ (sectionSpaceULiftIso p).hom)
    (ULift.up v)
  rw [hx] at h1
  have hx' : ((SSet.uliftFunctor.{w + 1, w}).map f ≫ (sectionSpaceULiftIso p).hom).app (op ⦋0⦌)
      (ULift.up v) =
      (sectionSpaceULiftIso p).hom.app (op ⦋0⦌) (ULift.up x) := by
    change (sectionSpaceULiftIso p).hom.app (op ⦋0⦌) (ULift.up (f.app (op ⦋0⦌) v)) = _
    rw [hx]
  rw [hx', sectionSpaceHomEquiv_uliftMap] at h2
  have key : lift ((SSet.uliftFunctor.{w + 1, w}).map (SSet.const v))
      (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S)) ≫ (β_ _ _).hom ≫
        Functor.LaxMonoidal.μ SSet.uliftFunctor.{w + 1, w} S Δ[0] =
      (SSet.uliftFunctor.{w + 1, w}).map (lift (SSet.const v) (𝟙 S) ≫ (β_ Δ[0] S).hom) := by
    have e1 : lift (SSet.const v) (𝟙 S) ≫ (β_ Δ[0] S).hom = lift (𝟙 S) (SSet.const v) := by
      simp
    have e2 : lift ((SSet.uliftFunctor.{w + 1, w}).map (SSet.const v))
        (𝟙 ((SSet.uliftFunctor.{w + 1, w}).obj S)) ≫ (β_ _ _).hom =
        lift (𝟙 _) ((SSet.uliftFunctor.{w + 1, w}).map (SSet.const v)) := by simp
    rw [e1, ← Category.assoc, e2, ← lift_map_comp_μ, CategoryTheory.Functor.map_id]
  rw [h2, h1, ← map_const, ← Category.assoc (lift (SSet.const v) (𝟙 S)), Functor.map_comp, ← key]
  simp only [Category.assoc]

/-- A vertex of the section space is a Cartesian section if and only if its universe lift is. -/
private theorem mem_cartesianSections_uliftIso_iff {S X : SSet.{w}} (p : X ⟶ S)
    (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    x ∈ (cartesianSections p).obj (op ⦋0⦌) ↔
      (sectionSpaceULiftIso p).hom.app (op ⦋0⦌) (ULift.up x) ∈
        (cartesianSections ((SSet.uliftFunctor.{w + 1, w}).map p)).obj (op ⦋0⦌) := by
  let L := SSet.uliftFunctor.{w + 1, w}
  let ff := fullyFaithfulSSetULift.{w, w + 1}
  rw [mem_cartesianSections_vertex, mem_cartesianSections_vertex, strictSectionVertexEquiv_uliftIso]
  constructor
  · intro h ε
    obtain ⟨ε₀, hε₀⟩ := ff.map_surjective ((uliftStdIso.{w, w + 1} ⦋1⦌).hom ≫ ε)
    have hε : ε = (uliftStdIso.{w, w + 1} ⦋1⦌).inv ≫ L.map ε₀ := by
      rw [hε₀, Iso.inv_hom_id_assoc]
    rw [hε, Category.assoc, ← Functor.map_comp]
    exact isCartesianEdge_uliftFunctor_map (h ε₀)
  · intro h ε
    apply isCartesianEdge_of_uliftFunctor_map
    have := h ((uliftStdIso.{w, w + 1} ⦋1⦌).inv ≫ L.map ε)
    rwa [Category.assoc, ← Functor.map_comp] at this

/-- The universe lift of a subcomplex, as a subcomplex of the universe lift. -/
private def uliftSubcomplex {K : SSet.{w}} (A : K.Subcomplex) :
    ((SSet.uliftFunctor.{w + 1, w}).obj K).Subcomplex where
  obj d := { x | x.down ∈ A.obj d }
  map f _ hx := A.map f hx

/-- The lifted subcomplex is isomorphic to the universe lift of the original subcomplex. -/
private def uliftSubcomplexIso {K : SSet.{w}} (A : K.Subcomplex) :
    (SSet.uliftFunctor.{w + 1, w}).obj (A : SSet.{w}) ≅ (uliftSubcomplex A : SSet.{w + 1}) :=
  NatIso.ofComponents (fun _ ↦ Equiv.toIso
    { toFun := fun x ↦ ⟨ULift.up x.down.val, x.down.property⟩
      invFun := fun x ↦ ULift.up ⟨x.val.down, x.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }) (fun _ ↦ rfl)

private theorem uliftSubcomplexIso_ι {K : SSet.{w}} (A : K.Subcomplex) :
    (uliftSubcomplexIso A).hom ≫ (uliftSubcomplex A).ι =
      (SSet.uliftFunctor.{w + 1, w}).map A.ι := rfl

private theorem range_le_of_iso_hom {C D : SSet.{w + 1}} (φ : C ≅ D) (A : C.Subcomplex)
    (B : D.Subcomplex) (h : ∀ d x, x ∈ A.obj d ↔ φ.hom.app d x ∈ B.obj d) :
    Subcomplex.range (A.ι ≫ φ.hom) ≤ B := by
  rintro d _ ⟨x, rfl⟩
  exact (h d x.val).1 x.property

private theorem range_le_of_iso_inv {C D : SSet.{w + 1}} (φ : C ≅ D) (A : C.Subcomplex)
    (B : D.Subcomplex) (h : ∀ d x, x ∈ A.obj d ↔ φ.hom.app d x ∈ B.obj d) :
    Subcomplex.range (B.ι ≫ φ.inv) ≤ A := by
  rintro d _ ⟨y, rfl⟩
  refine (h d _).2 ?_
  change (φ.inv ≫ φ.hom).app d y.val ∈ B.obj d
  rw [Iso.inv_hom_id]
  exact y.property

/-- Restricting an isomorphism to subcomplexes which correspond to each other. -/
private def subcomplexIsoOfIso {C D : SSet.{w + 1}} (φ : C ≅ D) (A : C.Subcomplex)
    (B : D.Subcomplex) (h : ∀ d x, x ∈ A.obj d ↔ φ.hom.app d x ∈ B.obj d) :
    (A : SSet.{w + 1}) ≅ (B : SSet.{w + 1}) where
  hom := Subcomplex.lift (A.ι ≫ φ.hom) (range_le_of_iso_hom φ A B h)
  inv := Subcomplex.lift (B.ι ≫ φ.inv) (range_le_of_iso_inv φ A B h)
  hom_inv_id := by
    apply (cancel_mono A.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    apply (cancel_mono B.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc, Subcomplex.lift_ι, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Category.id_comp]

private theorem subcomplexIsoOfIso_hom_ι {C D : SSet.{w + 1}} (φ : C ≅ D) (A : C.Subcomplex)
    (B : D.Subcomplex) (h : ∀ d x, x ∈ A.obj d ↔ φ.hom.app d x ∈ B.obj d) :
    (subcomplexIsoOfIso φ A B h).hom ≫ B.ι = A.ι ≫ φ.hom :=
  Subcomplex.lift_ι _ (range_le_of_iso_hom φ A B h)

private theorem mem_uliftCartesianSections_iff {S X : SSet.{w}} (p : X ⟶ S)
    (d : SimplexCategoryᵒᵖ)
    (x : ((SSet.uliftFunctor.{w + 1, w}).obj (sectionSpace p (𝟙 S))).obj d) :
    x ∈ (uliftSubcomplex (cartesianSections p)).obj d ↔
      (sectionSpaceULiftIso p).hom.app d x ∈
        (cartesianSections ((SSet.uliftFunctor.{w + 1, w}).map p)).obj d := by
  change (∀ v : ⦋0⦌ ⟶ d.unop, _) ↔ ∀ v : ⦋0⦌ ⟶ d.unop, _
  refine forall_congr' fun v ↦ ?_
  rw [← NatTrans.naturality_apply (sectionSpaceULiftIso p).hom v.op x]
  exact (mem_fullSubcategory_obj_zero _ _).symm.trans
    ((mem_cartesianSections_uliftIso_iff p _).trans (mem_fullSubcategory_obj_zero _ _))

/-- **Cartesian sections and the universe lift.** The Cartesian sections of the universe lift of
`p` are the universe lift of the Cartesian sections of `p`. -/
def cartesianSectionsULiftIso {S X : SSet.{w}} (p : X ⟶ S) :
    (SSet.uliftFunctor.{w + 1, w}).obj (cartesianSections p : SSet.{w}) ≅
      (cartesianSections ((SSet.uliftFunctor.{w + 1, w}).map p) : SSet.{w + 1}) :=
  uliftSubcomplexIso (cartesianSections p) ≪≫
    subcomplexIsoOfIso (sectionSpaceULiftIso p) _ _ (mem_uliftCartesianSections_iff p)

@[reassoc (attr := simp)]
theorem cartesianSectionsULiftIso_hom_ι {S X : SSet.{w}} (p : X ⟶ S) :
    (cartesianSectionsULiftIso p).hom ≫ (cartesianSections _).ι =
      (SSet.uliftFunctor.{w + 1, w}).map (cartesianSections p).ι ≫
        (sectionSpaceULiftIso p).hom := by
  rw [cartesianSectionsULiftIso, Iso.trans_hom, Category.assoc, subcomplexIsoOfIso_hom_ι,
    ← Category.assoc, uliftSubcomplexIso_ι]

/-- The universe lift of a strict fiber is the strict fiber of the universe lift. -/
def strictFiberULiftIso {S X : SSet.{w}} (p : X ⟶ S)
    (s : ((SSet.uliftFunctor.{w + 1, w}).obj S) _⦋0⦌) :
    (SSet.uliftFunctor.{w + 1, w}).obj
        (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s.down)) ≅
      pullback ((SSet.uliftFunctor.{w + 1, w}).map p)
        (SSet.const (X := (Δ[0] : SSet.{w + 1})) s) :=
  let : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{w + 1, w} := by
    unfold SSet.uliftFunctor
    infer_instance
  (((IsPullback.of_hasPullback p (SSet.const (X := (Δ[0] : SSet.{w})) s.down)).map
    SSet.uliftFunctor.{w + 1, w}).of_iso (Iso.refl _) (Iso.refl _) (uliftStdIso.{w, w + 1} ⦋0⦌)
    (Iso.refl _) (fst' := (SSet.uliftFunctor.{w + 1, w}).map (pullback.fst p (SSet.const s.down)))
    (snd' := (SSet.uliftFunctor.{w + 1, w}).map (pullback.snd p (SSet.const s.down)) ≫
      (uliftStdIso.{w, w + 1} ⦋0⦌).hom) (by simp) (by simp) (by simp) rfl).isoPullback

@[reassoc (attr := simp)]
theorem strictFiberULiftIso_hom_fst {S X : SSet.{w}} (p : X ⟶ S)
    (s : ((SSet.uliftFunctor.{w + 1, w}).obj S) _⦋0⦌) :
    (strictFiberULiftIso p s).hom ≫ pullback.fst _ _ =
      (SSet.uliftFunctor.{w + 1, w}).map (pullback.fst p (SSet.const s.down)) := by
  simp [strictFiberULiftIso]

/-- The identification of Cartesian sections with the universe lift is compatible with evaluation
at every vertex. -/
theorem cartesianSectionsULiftIso_hom_comp_evaluation {S X : SSet.{w}} (p : X ⟶ S)
    (s : ((SSet.uliftFunctor.{w + 1, w}).obj S) _⦋0⦌) :
    (cartesianSectionsULiftIso p).hom ≫
        cartesianSectionsEvaluation ((SSet.uliftFunctor.{w + 1, w}).map p) s =
      (SSet.uliftFunctor.{w + 1, w}).map (cartesianSectionsEvaluation p s.down) ≫
        (strictFiberULiftIso p s).hom := by
  apply pullback.hom_ext
  · simp only [cartesianSectionsEvaluation, Category.assoc, strictFiberULiftIso_hom_fst]
    rw [← Category.assoc (cartesianSectionsULiftIso p).hom,
      comp_strictFiberSectionEvaluation_fst, ← Functor.map_comp, Category.assoc,
      comp_strictFiberSectionEvaluation_fst, cartesianSectionsULiftIso_hom_ι,
      sectionSpaceHomEquiv_uliftMap, Functor.map_comp, ← Category.assoc]
    congr 1
    rw [← lift_map_comp_μ, CategoryTheory.Functor.map_id]
    rfl
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end ULift

end CartesianSectionsTransport

end

end HigherToposTheory
