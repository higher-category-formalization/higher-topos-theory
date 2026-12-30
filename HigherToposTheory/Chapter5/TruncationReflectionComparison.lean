module

public import HigherToposTheory.Chapter5.TruncationReflection
public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter4.LimitConeMorphisms
public import HigherToposTheory.Chapter5.TruncatedMorphisms
public import HigherToposTheory.Chapter5.PresentableSmallLimits
import all HigherToposTheory.Chapter5.SphericalFoldLocality
import all HigherToposTheory.Chapter5.TruncationFold
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.FactorizationSystems
public import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all LeanFormalizations.Quasicategories.KanHomotopyInverse

/-!
# Truncation commutes with left exact colimit-preserving functors

[HTT Proposition 5.5.6.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=518),
April 2017, printed p. 500. Colimit preservation sends the original spherical
folds to spherical folds and hence preserves the generated localization class.
Left exactness gives the restriction to the literal truncated subcategories.
-/

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory
open LeanFormalizations.Quasicategories hiding simplicialJoin simplicialJoinInl simplicialJoinInr
  simplicialJoinBifunctor
open HigherToposTheory.LocalEquivalences HigherToposTheory.TruncationReflection
open HigherToposTheory.EquivalenceCylinderBoundaryReduction
open scoped Simplicial

universe u a w

namespace HigherToposTheory.TruncationReflectionComparison

noncomputable section

public abbrev Tr (k : ℤ) (C : SSet.{u}) : SSet.{u} := truncatedObjects k C
public abbrev inc (k : ℤ) (C : SSet.{u}) : Tr k C ⟶ C := (truncatedObjects k C).ι

private theorem memTr {k : ℤ} {C : SSet.{u}} (x : (Tr k C) _⦋0⦌) :
    IsTruncatedObject k ((inc k C).app _ x) :=
  (mem_fullSubcategory_obj_zero _ _).1 x.property

private def trVertex {k : ℤ} {C : SSet.{u}} {x : C _⦋0⦌} (hx : IsTruncatedObject k x) :
    (Tr k C) _⦋0⦌ :=
  ⟨x, (mem_fullSubcategory_obj_zero _ _).2 hx⟩

variable {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {k : ℤ}
  {LC : C ⟶ Tr k C} {LD : D ⟶ Tr k D} {F : C ⟶ D}

private theorem unit_isIso_at_truncated
    (ηD : AdjunctionUnitTransformation LD (inc k D)) (hηD : ηD.IsUnit)
    (y : D _⦋0⦌) (hy : IsTruncatedObject k y) :
    IsIso (homMk (ηD.component y)) := by
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty k D)).ordinary
  let := ff.full
  let := ff.faithful
  rw [← ordinaryAdjunction_unit_app ηD hηD]
  exact (ordinaryAdjunction ηD hηD).isIso_unit_app_of_iso
    (X := mk (trVertex hy)) (Iso.refl _)


public abbrev Fn (A D : SSet.{u}) : SSet.{u} := (ihom A).obj D

private def postcomposeUnitCylinder {A D : SSet.{u}} (H : D ⊗ Δ[1] ⟶ D) :
    Fn A D ⊗ Δ[1] ⟶ Fn A D :=
  curry (lift (A ◁ fst (Fn A D) (Δ[1] : SSet.{u}) ≫ (ihom.ev A).app D)
    (snd A (Fn A D ⊗ (Δ[1] : SSet.{u})) ≫ snd (Fn A D) (Δ[1] : SSet.{u})) ≫ H)

private theorem postcomposeUnitCylinder_change {A D T : SSet.{u}} (H : D ⊗ Δ[1] ⟶ D)
    (p : T ⟶ Fn A D) (q : T ⟶ Δ[1]) :
    uncurry (lift p q ≫ postcomposeUnitCylinder H) =
      lift (uncurry p) (snd A T ≫ q) ≫ H := by
  rw [postcomposeUnitCylinder, uncurry_natural_left, uncurry_curry, uncurry_eq]
  rw [← Category.assoc]
  congr 1

private def postcomposeUnit {A D : SSet.{u}} {R : D ⟶ D} (η : Homotopy (𝟙 D) R) :
    Homotopy (𝟙 (Fn A D)) ((ihom A).map R) :=
  simplicialHomotopyOfCylinder (postcomposeUnitCylinder η.h)
    (by
      apply uncurry_injective
      change uncurry (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ _) = _
      rw [postcomposeUnitCylinder_change, SSet.comp_const]
      change (uncurry (𝟙 _) ≫ ι₀) ≫ η.h = _
      simp [Category.assoc])
    (by
      apply uncurry_injective
      change uncurry (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ _) = _
      rw [postcomposeUnitCylinder_change, ← Category.id_comp ((ihom A).map R),
        uncurry_natural_right, SSet.comp_const]
      change (uncurry (𝟙 _) ≫ ι₁) ≫ η.h = _
      rw [Category.assoc, η.h₁])

public def cylinderToEdge {A D : SSet.{u}} {f g : A ⟶ D} (H : Homotopy f g) :
    (Fn A D).Edge (functionSpaceVertexEquiv A D f) (functionSpaceVertexEquiv A D g) :=
  Edge.mk (SSet.yonedaEquiv (curry H.h))
    (by
      change (Fn A D).map (SimplexCategory.δ (1 : Fin 2)).op _ = _
      rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ curry H.h) = _
      rw [← curry_natural_left, whiskerLeft_δ_source, Category.assoc,
        H.h₀, curry_fst, functionSpaceDiagramPoint, Equiv.apply_symm_apply])
    (by
      change (Fn A D).map (SimplexCategory.δ (0 : Fin 2)).op _ = _
      rw [SSet.yonedaEquiv_naturality]
      change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ curry H.h) = _
      rw [← curry_natural_left, whiskerLeft_δ_target, Category.assoc,
        H.h₁, curry_fst, functionSpaceDiagramPoint, Equiv.apply_symm_apply])

private theorem uncurry_constFunctor {A D T : SSet.{u}} (f : A ⟶ D) :
    uncurry (SSet.const (functionSpaceVertexEquiv A D f) : T ⟶ Fn A D) =
      fst A T ≫ f := by
  have h := uncurry_functionSpaceDiagramPoint f T
  simpa only [functionSpaceDiagramPoint, SSet.yonedaEquiv_symm_zero, SSet.comp_const] using h

private theorem postcomposeUnit_edge_evaluation {A D : SSet.{u}} {R : D ⟶ D}
    (η : Homotopy (𝟙 D) R) (f : A ⟶ D) (x : A _⦋0⦌) :
    ((Edge.ofSimplicialObjectHomotopy (postcomposeUnit (A := A) η).toSimplicialObjectHomotopy
      (functionSpaceVertexEquiv A D f)).map (PointwiseIsomorphisms.evaluation A D x)).edge =
      (Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy (f.app _ x)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
    simplicialHomotopy_component_yoneda]
  let q := lift (SSet.const (functionSpaceVertexEquiv A D f)) (𝟙 (Δ[1] : SSet.{u}))
  change q ≫ postcomposeUnitCylinder η.h ≫ PointwiseIsomorphisms.evaluation A D x = _
  rw [← Category.assoc, PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift,
    SSet.comp_const, Category.comp_id, ← lift_whiskerLeft, Category.assoc, ← uncurry_eq]
  rw [show lift (SSet.const x) q = lift (SSet.const x) (𝟙 _) ≫ A ◁ q by
    rw [lift_whiskerLeft, Category.id_comp], Category.assoc, ← uncurry_natural_left]
  rw [show q ≫ postcomposeUnitCylinder η.h =
      lift (SSet.const (functionSpaceVertexEquiv A D f)) (𝟙 (Δ[1] : SSet.{u})) ≫
        postcomposeUnitCylinder η.h from rfl, postcomposeUnitCylinder_change, uncurry_constFunctor]
  rw [← Category.assoc, comp_lift, lift_fst_assoc, lift_snd_assoc, SSet.const_comp, Category.comp_id]

private theorem cylinderToEdge_post_evaluation {A D B : SSet.{u}} {f g : A ⟶ D}
    (H : Homotopy f g) (m : D ⟶ B) (x : A _⦋0⦌) :
    (((cylinderToEdge H).map ((ihom A).map m)).map
      (PointwiseIsomorphisms.evaluation A B x)).edge =
      ((Edge.ofSimplicialObjectHomotopy H.toSimplicialObjectHomotopy x).map m).edge := by
  apply SSet.yonedaEquiv.symm.injective
  simp only [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change (curry H.h ≫ (ihom A).map m) ≫ PointwiseIsomorphisms.evaluation A B x = _
  rw [simplicialHomotopy_component_yoneda, ← curry_natural_right]
  rw [PointwiseIsomorphisms.evaluation, ← Category.assoc, comp_lift, SSet.comp_const,
    Category.comp_id]
  rw [show lift (SSet.const x) (curry (H.h ≫ m)) =
    lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ A ◁ curry (H.h ≫ m) by
    rw [lift_whiskerLeft, Category.id_comp], Category.assoc, whiskerLeft_curry_ihom_ev_app,
    Category.assoc]

public def imageUnit {C D : SSet.{u}} {RC : C ⟶ C}
    (F : C ⟶ D) (η : Homotopy (𝟙 C) RC) : Homotopy F (RC ≫ F) :=
  simplicialHomotopyOfCylinder (η.h ≫ F)
    (by rw [η.h₀_assoc, Category.id_comp])
    (by rw [η.h₁_assoc])

private def precomposeUnit {A D : SSet.{u}} {R : D ⟶ D}
    (η : Homotopy (𝟙 D) R) (f : A ⟶ D) : Homotopy f (f ≫ R) :=
  simplicialHomotopyOfCylinder ((f ▷ (Δ[1] : SSet.{u})) ≫ η.h)
    (by rw [ι₀_comp_assoc, η.h₀, Category.comp_id])
    (by rw [ι₁_comp_assoc, η.h₁])

private theorem postcomposeUnit_edge {A D : SSet.{u}} {R : D ⟶ D}
    (η : Homotopy (𝟙 D) R) (f : A ⟶ D) :
    (Edge.ofSimplicialObjectHomotopy (postcomposeUnit (A := A) η).toSimplicialObjectHomotopy
      (functionSpaceVertexEquiv A D f)).edge =
      (cylinderToEdge (precomposeUnit η f)).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [simplicialHomotopy_component_yoneda]
  change lift (SSet.const (functionSpaceVertexEquiv A D f)) (𝟙 (Δ[1] : SSet.{u})) ≫
    postcomposeUnitCylinder η.h = SSet.yonedaEquiv.symm
      (SSet.yonedaEquiv (curry ((f ▷ (Δ[1] : SSet.{u})) ≫ η.h)))
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [postcomposeUnitCylinder_change, uncurry_curry, uncurry_constFunctor, Category.comp_id]
  congr 1

private theorem imageUnit_component {C D : SSet.{u}} {RC : C ⟶ C} (F : C ⟶ D)
    (η : Homotopy (𝟙 C) RC) (x : C _⦋0⦌) :
    (Edge.ofSimplicialObjectHomotopy (imageUnit F η).toSimplicialObjectHomotopy x).edge =
      ((Edge.ofSimplicialObjectHomotopy η.toSimplicialObjectHomotopy x).map F).edge := by
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda,
    simplicialHomotopy_component_yoneda]
  exact (Category.assoc _ _ _).symm


public def postcomposeUnitAt {A D : SSet.{u}} {R : D ⟶ D}
    (η : Homotopy (𝟙 D) R) (f : A ⟶ D) :=
  Edge.ofSimplicialObjectHomotopy (postcomposeUnit (A := A) η).toSimplicialObjectHomotopy
    (functionSpaceVertexEquiv A D f)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_unit_triangle {A D : SSet.{u}} [D.Quasicategory]
    {R : D ⟶ D} (η : Homotopy (𝟙 D) R) {f g : A ⟶ D} (H : Homotopy f g)
    (hd : IsIso (homMk ((cylinderToEdge H).map ((ihom A).map R))))
    (hc : IsIso (homMk (postcomposeUnitAt η g))) :
    ∃ e : (Fn A D).Edge (((ihom A).map R).app _ (functionSpaceVertexEquiv A D f))
        (functionSpaceVertexEquiv A D g),
      IsIso (homMk e) ∧ Nonempty ((postcomposeUnitAt η f).CompStruct e (cylinderToEdge H)) := by
  let a := cylinderToEdge H
  let b := postcomposeUnitAt η f
  let c := postcomposeUnitAt η g
  let r := a.map ((ihom A).map R)
  let h := (postcomposeUnit (A := A) η).toSimplicialObjectHomotopy
  have hnat := (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy h a)).trans
    (homMk_comp_homMk (Edge.CompStruct.ofSimplicialObjectHomotopy' h a)).symm
  have hi : a.map (𝟙 _) = a := Edge.ext rfl
  rw [hi] at hnat
  change homMk a ≫ homMk c = homMk b ≫ homMk r at hnat
  have ir : IsIso (homMk r) := hd
  have ic : IsIso (homMk c) := hc
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom (homMk r ≫ inv (homMk c))
  refine ⟨e, by rw [he]; infer_instance, ArrowHomotopyComparison.compStruct_of_homMk_comp_eq ?_⟩
  change homMk b ≫ homMk e = homMk a
  rw [he, ← Category.assoc, ← hnat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private def restricted {C D : SSet.{u}} {k : ℤ} (F : C ⟶ D)
    (h : ∀ x : (Tr k C) _⦋0⦌, IsTruncatedObject k (F.app _ ((inc k C).app _ x))) :
    Tr k C ⟶ Tr k D :=
  Subcomplex.lift (inc k C ≫ F) (range_le_fullSubcategory_of_vertices _ _ h)

private theorem restricted_inc {C D : SSet.{u}} {k : ℤ} {F : C ⟶ D}
    (h : ∀ x : (Tr k C) _⦋0⦌, IsTruncatedObject k (F.app _ ((inc k C).app _ x))) :
    restricted F h ≫ inc k D = inc k C ≫ F :=
  Subcomplex.lift_ι _ _

omit [C.Quasicategory] in
private theorem isIso_postcomposeUnitAt_of_truncated
    (ηD : AdjunctionUnitTransformation LD (inc k D)) (hηD : ηD.IsUnit)
    (f : C ⟶ D) (hf : ∀ x : C _⦋0⦌, IsTruncatedObject k (f.app _ x)) :
    IsIso (homMk (postcomposeUnitAt ηD f)) := by
  apply (PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro x
  apply (isIso_homMk_iff_same_edge _).1
  rw [postcomposeUnitAt, postcomposeUnit_edge_evaluation]
  exact (isIso_homMk_iff_same_edge _).2 (unit_isIso_at_truncated ηD hηD _ (hf x))

omit [C.Quasicategory] in
private theorem isIso_imageUnit_postcompose_reflection
    (ηC : AdjunctionUnitTransformation LC (inc k C))
    (h : ∀ x, IsIso (homMk (((ηC.component x).map F).map LD))) :
    IsIso (homMk ((cylinderToEdge (imageUnit F ηC)).map
      ((ihom C).map (LD ≫ inc k D)))) := by
  apply (PointwiseIsomorphisms.isIso_homMk_iff _).2
  intro x
  apply (isIso_homMk_iff_same_edge _).1
  rw [cylinderToEdge_post_evaluation, Edge.map_edge, imageUnit_component]
  let := h x
  exact (isIso_homMk_iff_same_edge _).2
    (show IsIso ((mapHomotopyCategory (inc k D)).map
      (homMk (((ηC.component x).map F).map LD))) from inferInstance)

set_option backward.isDefEq.respectTransparency false in
private theorem preserves_arrow_colimit
    (hC : PresheafAmbient.AdmitsSmallColimits.{a,u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{a,u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{a,u} F)
    {K : SSet.{u}} [FunctorToTypes.Small.{a} K]
    (q : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
    (hq : IsColimitDiagram q) :
    IsColimitDiagram (q ≫ (ihom (Δ[1] : SSet.{u})).map F) := by
  apply (isColimitDiagram_functorSimplicialSet_iff _ (fun x ↦ hD _)).2
  intro x
  rw [Category.assoc, ihom_map_comp_evalAtVertex, ← Category.assoc]
  exact hF _ ((isColimitDiagram_functorSimplicialSet_iff q (fun y ↦ hC _)).1 hq x)

set_option backward.isDefEq.respectTransparency false in
private theorem isStronglySaturated_preimage
    (hC : PresheafAmbient.AdmitsSmallColimits.{a,u} C)
    (hD : PresheafAmbient.AdmitsSmallColimits.{a,u} D)
    (hF : PresheafAmbient.PreservesSmallColimits.{a,u} F)
    {T : Set ((Δ[1] : SSet.{u}) ⟶ D)} (hT : IsStronglySaturated.{u,a} T) :
    IsStronglySaturated.{u,a} {f | f ≫ F ∈ T} := by
  let post := (ihom (Δ[1] : SSet.{u})).map F
  have edgePost {K : SSet.{u}} (q : K ⟶ (ihom (Δ[1] : SSet.{u})).obj C)
      (x : K _⦋0⦌) :
      edgeOfArrowVertex ((q ≫ post).app (op ⦋0⦌) x) =
        edgeOfArrowVertex (q.app (op ⦋0⦌) x) ≫ F :=
    postcomp_arrow_vertex F _
  constructor
  · intro s hs h₀
    have hsq : arrowCoherentPushoutSquare (s ≫ post) = arrowCoherentPushoutSquare s ≫ F := by
      simp only [post, arrowCoherentPushoutSquare, arrowCoherentSquare_eq, uncurry_natural_right,
        ← Category.assoc]
    let : FunctorToTypes.Small.{a} (Λ[2, 0] : SSet.{u}) := fun _ ↦ inferInstance
    have hc : IsColimitDiagram (arrowCoherentPushoutSquare (s ≫ post)) :=
      hsq ▸ hF _ hs
    rw [Set.mem_ofPred_eq, ← edgePost]
    exact hT.pushout hc (by rwa [edgePost])
  · intro K q hK hq hbase
    let := hK
    rw [Set.mem_ofPred_eq, ← edgePost]
    apply hT.colimit hK (preserves_arrow_colimit hC hD hF q hq)
    intro x
    rw [← Category.assoc, edgePost]
    exact hbase x
  · intro s
    simpa only [Set.mem_ofPred_eq, Category.assoc] using hT.twoOfThree (s ≫ F)

set_option backward.isDefEq.respectTransparency false in
omit [C.Quasicategory] in
private theorem fold_map_isLocalEquivalence {n : ℤ} (hn : -2 ≤ n)
    (hF : PresheafAmbient.PreservesSmallColimits.{a,u} F)
    {x : C _⦋0⦌}
    (q : ConstantColimitFold (∂Δ[(n + 2).toNat] : SSet.{u}) C x)
    {S : Set ((Δ[1] : SSet.{u}) ⟶ D)}
    (hS : ∀ z, IsLocal S z ↔ IsTruncatedObject n z) :
    IsLocalEquivalence S (q.edge ≫ F) := by
  let K := (∂Δ[(n + 2).toNat] : SSet.{u})
  let : FunctorToTypes.Small.{a} K := fun _ ↦ inferInstance
  let q' : ConstantColimitFold K D (F.app (op ⦋0⦌) x) :=
    ⟨q.diagram ≫ F, by rw [← Category.assoc]; exact hF _ q.isColimit,
      by rw [← Category.assoc, q.constantFace, SSet.const_comp]⟩
  have hq : q'.edge = q.edge ≫ F := by simp only [ConstantColimitFold.edge, q', K, Category.assoc]
  rw [← hq, isLocalEquivalence_iff_nativePrecomposition]
  intro z hz
  have ht := (hS z).1 ((isLocal_iff_nativePrecomposition S z).2 hz)
  exact (fold_isIso_nativePrecomposition_iff_truncated hn q' z).2 (ht _)

/-- The localization class between the two original truncation reflectors is
preserved by the given colimit-preserving functor. -/
public theorem sends_truncationEquivalences
    {B E : SSet.{max (a + 1) w}} [B.Quasicategory] [E.Quasicategory]
    {f : B ⟶ E} {n : ℤ} (hn : -2 ≤ n)
    (hB : IsIndPresentableQuasicategory.{a,w} B) (hE : IsIndPresentableQuasicategory.{a,w} E)
    (hf : PresheafAmbient.PreservesSmallColimits.{a} f)
    {LB : B ⟶ Tr n B} {LE : E ⟶ Tr n E}
    (hLB : IsQuasicategoryLeftAdjoint LB (inc n B))
    (hLE : IsQuasicategoryLeftAdjoint LE (inc n E))
    (g : (Δ[1] : SSet.{max (a + 1) w}) ⟶ B) (hg : IsEquivalenceEdge (g ≫ LB)) :
    IsEquivalenceEdge ((g ≫ f) ≫ LE) := by
  obtain ⟨fold, S, hSmall, hSub, hS⟩ := exists_small_spherical_fold_family hn hB
  obtain ⟨_, T, _, _, hT⟩ := exists_small_spherical_fold_family hn hE
  have hPS : localObjects S = truncatedObjectProperty n B :=
    funext fun x ↦ propext (hS (HomotopyCategory.objEquiv x))
  have hPT : localObjects T = truncatedObjectProperty n E :=
    funext fun x ↦ propext (hT (HomotopyCategory.objEquiv x))
  have hSat : g ∈ stronglySaturatedClosure.{max (a + 1) w,a} S := by
    suffices ∀ (L : B ⟶ (truncatedObjects n B : SSet.{max (a + 1) w})),
        IsQuasicategoryLeftAdjoint L (truncatedObjects n B).ι →
        IsEquivalenceEdge (g ≫ L) → g ∈ stronglySaturatedClosure.{max (a + 1) w,a} S by
      exact this LB hLB hg
    change ∀ (L : B ⟶ (fullSubcategory B (truncatedObjectProperty n B) : SSet.{max (a + 1) w})),
      IsQuasicategoryLeftAdjoint L (fullSubcategory B (truncatedObjectProperty n B)).ι →
      IsEquivalenceEdge (g ≫ L) → g ∈ stronglySaturatedClosure.{max (a + 1) w,a} S
    rw [← hPS]
    intro L hL
    exact (mem_stronglySaturatedClosure_iff_isEquivalenceEdge_reflector
      hB.2 (hasLocalReplacements_of_small hB S) hL g).2
  have hMap : S ⊆ {g' | IsLocalEquivalence T (g' ≫ f)} := by
    intro g' hg'
    obtain ⟨x, rfl⟩ := hSub hg'
    have h := fun x ↦ @hB.2 _ (fun _ ↦ inferInstance) (SSet.const x :
      (∂Δ[(n + 2).toNat] : SSet.{max (a + 1) w}) ⟶ B)
    change IsLocalEquivalence T (edgeOfArrowVertex (fold.arrowFamily.app (op ⦋0⦌) x) ≫ f)
    rw [fold.arrowFamily_app h x]
    exact fold_map_isLocalEquivalence hn hf (fold.evaluate h x) hT
  have hLocal : IsLocalEquivalence T (g ≫ f) :=
    mem_stronglySaturatedClosure_iff.1 hSat _ (isStronglySaturated_preimage hB.2 hE.2 hf
      (isStronglySaturated_isLocalEquivalence (fun K hK d ↦ @hE.2 K hK d) T)) hMap
  suffices ∀ (L : E ⟶ (truncatedObjects n E : SSet.{max (a + 1) w})),
      IsQuasicategoryLeftAdjoint L (truncatedObjects n E).ι → IsEquivalenceEdge ((g ≫ f) ≫ L) by
    exact this LE hLE
  change ∀ (L : E ⟶ (fullSubcategory E (truncatedObjectProperty n E) : SSet.{max (a + 1) w})),
    IsQuasicategoryLeftAdjoint L (fullSubcategory E (truncatedObjectProperty n E)).ι →
    IsEquivalenceEdge ((g ≫ f) ≫ L)
  rw [← hPT]
  intro L hL
  exact (isLocalEquivalence_iff_isEquivalenceEdge_reflector hE.2 hL (g ≫ f)).1 hLocal

private theorem edge_isEquivalence_iff {A : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) ↔ IsIso (homMk e) := by
  rw [IsEquivalenceEdge, Equiv.apply_symm_apply]
  exact isIso_homMk_iff_same_edge e

private theorem map_edge_map {A B : SSet.{u}} {x y : A _⦋0⦌} (e : A.Edge x y) (f : A ⟶ B) :
    SSet.yonedaEquiv.symm (e.map f).edge = SSet.yonedaEquiv.symm e.edge ≫ f := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]

private theorem exists_finite_limits
    {B : SSet.{max (a + 1) w}} [B.Quasicategory] (hB : IsIndPresentableQuasicategory.{a,w} B)
    {K : SSet.{max (a + 1) w}} (hK : K.Finite) (p : K ⟶ B) :
    ∃ c, IsInfinityLimit p c := by
  let := hK
  let : FunctorToTypes.Small.{a} K := fun _ ↦ inferInstance
  obtain ⟨q, hq, hlim⟩ :=
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory B).2 hB).exists_limitDiagram p
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  simpa only [Equiv.apply_symm_apply] using hlim

private theorem lift_comparison {A E : SSet.{u}} [E.Quasicategory] {n : ℤ}
    {g h : A ⟶ Tr n E} {x y : (Fn A E) _⦋0⦌}
    (e : (Fn A E).Edge x y)
    (hx : x = functionSpaceVertexEquiv A E (g ≫ inc n E))
    (hy : y = functionSpaceVertexEquiv A E (h ≫ inc n E))
    (he : IsIso (homMk e)) :
    ∃ H : Homotopy g h, IsEquivalenceCylinder H.h ∧
      H.h ≫ inc n E = uncurry (SSet.yonedaEquiv.symm e.edge) := by
  subst x y
  let V := truncatedObjects n E
  let j := inc n E
  let H := uncurry (SSet.yonedaEquiv.symm e.edge)
  obtain ⟨h₀, h₁⟩ := cylinder_uncurry_edge_endpoints e
  have hr (m : A ⟶ Tr n E) : Subcomplex.range (m ≫ j) ≤ V :=
    range_le_fullSubcategory_of_vertices _ _ fun x ↦ memTr (m.app (op ⦋0⦌) x)
  have hRange := cylinder_range_le_fullSubcategory (truncatedObjectProperty n E) H
    (h₀.symm ▸ hr g) (h₁.symm ▸ hr h)
  let J := Subcomplex.lift H hRange
  have hJ : J ≫ j = H := Subcomplex.lift_ι _ _
  have hJ₀ : ι₀ ≫ J = g := (cancel_mono j).1 (by rw [Category.assoc, hJ, h₀])
  have hJ₁ : ι₁ ≫ J = h := (cancel_mono j).1 (by rw [Category.assoc, hJ, h₁])
  refine ⟨simplicialHomotopyOfCylinder J hJ₀ hJ₁, ?_, hJ⟩
  let : (Tr n E).Quasicategory := fullSubcategory_quasicategory _
  have hH : IsEquivalenceCylinder H := by
    unfold IsEquivalenceCylinder
    rw [curry_uncurry, Equiv.apply_symm_apply]
    exact (isIso_homMk_iff_same_edge e).2 he
  change IsEquivalenceCylinder J
  apply (isEquivalenceCylinder_iff J).2
  intro t
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty n E)).ordinary
  let := ff.full
  let := ff.faithful
  have ht : ((Edge.mk' (cylinderEdge J t)).map j).edge = cylinderEdge H t := by
    rw [Edge.map_edge, Edge.mk'_edge, cylinderEdge, ← SSet.yonedaEquiv_comp, Category.assoc, hJ,
      cylinderEdge]
  have hm : IsIso (homMk ((Edge.mk' (cylinderEdge J t)).map j)) :=
    (isIso_homMk_iff_same_edge _).1 (ht.symm ▸ (isEquivalenceCylinder_iff H).1 hH t)
  change IsIso ((mapHomotopyCategory j).map (homMk (Edge.mk' (cylinderEdge J t)))) at hm
  exact isIso_of_reflects_iso _ (mapHomotopyCategory j)

public section

/-- The target unit in the triangle is the original target unit evaluated on the original functor. -/
theorem targetUnit_edge {A D : SSet.{u}} {R : D ⟶ D}
    (η : Homotopy (𝟙 D) R) (f : A ⟶ D) :
    (postcomposeUnitAt η f).edge =
      SSet.yonedaEquiv (curry ((f ▷ (Δ[1] : SSet.{u})) ≫ η.h)) :=
  postcomposeUnit_edge η f

/-- The other side of the triangle is the original source unit followed by
the original functor. -/
theorem sourceUnit_edge {A D : SSet.{u}} {R : A ⟶ A}
    (η : Homotopy (𝟙 A) R) (f : A ⟶ D) :
    (cylinderToEdge (imageUnit f η)).edge = SSet.yonedaEquiv (curry (η.h ≫ f)) := by
  rfl

/-- The comparison in the ambient target already lies in the literal
truncated target. Its cylinder recovers the very same comparison edge
after inclusion. -/
theorem comparison_in_truncated_target {A E : SSet.{u}} [E.Quasicategory] {n : ℤ}
    {f : A ⟶ E} {LC : A ⟶ Tr n A} {LE : E ⟶ Tr n E} {fn : Tr n A ⟶ Tr n E}
    (hfn : fn ≫ inc n E = inc n A ≫ f)
    (e : (Fn A E).Edge
      (((ihom A).map (LE ≫ inc n E)).app (op ⦋0⦌) (functionSpaceVertexEquiv A E f))
      (functionSpaceVertexEquiv A E ((LC ≫ inc n A) ≫ f)))
    (he : IsIso (homMk e)) :
    ∃ H : Homotopy (f ≫ LE) (LC ≫ fn), IsEquivalenceCylinder H.h ∧
      H.h ≫ inc n E = uncurry (SSet.yonedaEquiv.symm e.edge) := by
  have hx : ((ihom A).map (LE ≫ inc n E)).app (op ⦋0⦌) (functionSpaceVertexEquiv A E f) =
      functionSpaceVertexEquiv A E ((f ≫ LE) ≫ inc n E) := by
    rw [functionSpaceVertexEquiv_post, Category.assoc]
  have hy' : (LC ≫ fn) ≫ inc n E = (LC ≫ inc n A) ≫ f :=
    (Category.assoc _ _ _).trans ((congrArg (LC ≫ ·) hfn).trans (Category.assoc _ _ _).symm)
  exact lift_comparison (n := n) (g := f ≫ LE) (h := LC ≫ fn) e hx
    (congrArg (functionSpaceVertexEquiv A E) hy'.symm) he

/-- For the two supplied truncation reflections, the restriction of the
original functor and the equivalence of composites respect the supplied units
via a triangle in the functor quasicategory. -/
theorem exists_comparison_of_reflections
    {B E : SSet.{max (a + 1) w}} [B.Quasicategory] [E.Quasicategory]
    {n : ℤ} (hn : -2 ≤ n)
    (hB : IsIndPresentableQuasicategory.{a,w} B) (hE : IsIndPresentableQuasicategory.{a,w} E)
    {f : B ⟶ E} (hf : IsLeftExact f) (hc : PresheafAmbient.PreservesSmallColimits.{a} f)
    {LB : B ⟶ Tr n B} {LE : E ⟶ Tr n E}
    (ηB : AdjunctionUnitTransformation LB (inc n B)) (hηB : ηB.IsUnit)
    (ηE : AdjunctionUnitTransformation LE (inc n E)) (hηE : ηE.IsUnit) :
    ∃ fn : Tr n B ⟶ Tr n E, fn ≫ inc n E = inc n B ≫ f ∧
      ∃ e : (Fn B E).Edge
          (((ihom B).map (LE ≫ inc n E)).app _ (functionSpaceVertexEquiv B E f))
          (functionSpaceVertexEquiv B E ((LB ≫ inc n B) ≫ f)),
        IsIso (homMk e) ∧
          Nonempty ((postcomposeUnitAt ηE f).CompStruct e (cylinderToEdge (imageUnit f ηB))) := by
  have hRestrict (x : (Tr n B) _⦋0⦌) :
      IsTruncatedObject n (f.app _ ((inc n B).app _ x)) :=
    hf.isTruncatedObject_map (fun _ ↦ exists_finite_limits hB) n (memTr x)
  let : (Tr n B).Quasicategory := fullSubcategory_quasicategory _
  let : (Tr n E).Quasicategory := fullSubcategory_quasicategory _
  have hLB := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation LB (inc n B)).2 ⟨ηB, hηB⟩
  have hLE := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation LE (inc n E)).2 ⟨ηE, hηE⟩
  refine ⟨restricted f hRestrict, restricted_inc hRestrict, ?_⟩
  apply exists_unit_triangle ηE (imageUnit f ηB)
  · apply isIso_imageUnit_postcompose_reflection
    intro x
    apply (edge_isEquivalence_iff _).1
    rw [map_edge_map, map_edge_map]
    apply sends_truncationEquivalences hn hB hE hc hLB hLE
    rw [← map_edge_map]
    exact (edge_isEquivalence_iff _).2 (unit_inverted_by_localization ηB hηB
      (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty n B)) x)
  · exact isIso_postcomposeUnitAt_of_truncated ηE hηE _ fun x ↦ hRestrict (LB.app _ x)

/-- **HTT Proposition 5.5.6.28.** The original left exact colimit-preserving
functor commutes with truncation at every printed degree. Both reflections
come from presentability and the comparison triangle uses their coherent units. -/
theorem exists_truncationComparison
    {B E : SSet.{max (a + 1) w}} [B.Quasicategory] [E.Quasicategory]
    {n : ℤ} (hn : -2 ≤ n)
    (hB : IsIndPresentableQuasicategory.{a,w} B) (hE : IsIndPresentableQuasicategory.{a,w} E)
    {f : B ⟶ E} (hf : IsLeftExact f) (hc : PresheafAmbient.PreservesSmallColimits.{a} f) :
    ∃ (LB : B ⟶ Tr n B) (LE : E ⟶ Tr n E)
      (ηB : AdjunctionUnitTransformation LB (inc n B))
      (ηE : AdjunctionUnitTransformation LE (inc n E)),
      ηB.IsUnit ∧ ηE.IsUnit ∧
      ∃ fn : Tr n B ⟶ Tr n E, fn ≫ inc n E = inc n B ≫ f ∧
        ∃ e : (Fn B E).Edge
            (((ihom B).map (LE ≫ inc n E)).app _ (functionSpaceVertexEquiv B E f))
            (functionSpaceVertexEquiv B E ((LB ≫ inc n B) ≫ f)),
          IsIso (homMk e) ∧
            Nonempty ((postcomposeUnitAt ηE f).CompStruct e (cylinderToEdge (imageUnit f ηB))) ∧
            ∃ H : Homotopy (f ≫ LE) (LB ≫ fn), IsEquivalenceCylinder H.h ∧
              H.h ≫ inc n E = uncurry (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨_, LB, _, ⟨ηB, hηB, _⟩, _⟩ := exists_accessibleTruncationReflection hn hB
  obtain ⟨_, LE, _, ⟨ηE, hηE, _⟩, _⟩ := exists_accessibleTruncationReflection hn hE
  obtain ⟨fn, hfn, e, he, ht⟩ := exists_comparison_of_reflections hn hB hE hf hc ηB hηB ηE hηE
  exact ⟨LB, LE, ηB, ηE, hηB, hηE, fn, hfn, e, he, ht,
    comparison_in_truncated_target (LC := LB) (LE := LE) hfn e he⟩

end
end
end HigherToposTheory.TruncationReflectionComparison
