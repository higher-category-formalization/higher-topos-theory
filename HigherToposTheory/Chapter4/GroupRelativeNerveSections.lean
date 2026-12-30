module

public import HigherToposTheory.Chapter7.RelativeNerveMappingSections
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveCodiscrete
public import Mathlib.CategoryTheory.SingleObj
public import HigherToposTheory.Chapter3.RelativeNerveFunctoriality
public import HigherToposTheory.Chapter4.LeftFibrationSectionEquivalences
public import HigherToposTheory.Chapter1.GeometricKanComparison

/-!
# Relative nerve sections for group actions

For a group `G`, the free diagram on the identity of `N(BG)` identifies with
its homogeneous free contractible resolution, the nerve of the codiscrete
category on `G`. A free-diagram simplex consists of a chain `σ` and a final
arrow `b`; its homogeneous coordinates are `b * σ(i,last)`. This comparison
identifies actual relative nerve sections with equivariant simplicial maps
from the homogeneous resolution.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits Opposite SSet MonoidalCategory HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

namespace GroupRelativeNerve

variable (G : Type) [Group G]

/-- The one-object group category's native identity slice object. -/
abbrev groupNerveIdentity : Over (nerve (SingleObj G)) := Over.mk (𝟙 _)

/-- Homogeneous coordinates for a chain with an additional final arrow. -/
def groupChainCoordinates {k : ℕ} (σ : ComposableArrows (SingleObj G) k) (b : G) :
    Fin (k + 1) → G := fun i => b * σ.map (homOfLE (Fin.le_last i))

/-- The final coordinate recovers the chosen final arrow. -/
@[simp] theorem groupChainCoordinates_last {k : ℕ} (σ : ComposableArrows (SingleObj G) k)
    (b : G) : groupChainCoordinates G σ b (Fin.last k) = b := by
  have he : homOfLE (Fin.le_last (Fin.last k)) = 𝟙 (Fin.last k) := Subsingleton.elim _ _
  rw [groupChainCoordinates, he, σ.map_id, SingleObj.id_as_one, mul_one]

/-- Every arrow of the chain is the relative difference of its homogeneous coordinates. -/
theorem groupChainCoordinates_map {k : ℕ} (σ : ComposableArrows (SingleObj G) k)
    (b : G) {i j : Fin (k + 1)} (f : i ⟶ j) :
    (groupChainCoordinates G σ b j)⁻¹ * groupChainCoordinates G σ b i = σ.map f := by
  have he : f ≫ homOfLE (Fin.le_last j) = homOfLE (Fin.le_last i) := Subsingleton.elim _ _
  have hh := (σ.map_comp f (homOfLE (Fin.le_last j))).symm
  rw [he] at hh
  unfold groupChainCoordinates
  change (b * σ.map (homOfLE (Fin.le_last j)))⁻¹ *
    (b * σ.map (homOfLE (Fin.le_last i))) = σ.map f
  change σ.map (homOfLE (Fin.le_last j)) * σ.map f = σ.map (homOfLE (Fin.le_last i)) at hh
  rw [← hh, ← mul_assoc b, inv_mul_cancel_left]

/-- The native group chain with a last-vertex arrow is equivalent to all
homogeneous coordinates, with no missing simplices or identifications. -/
def groupChainCoordinatesEquiv (k : ℕ) : (ComposableArrows (SingleObj G) k × G) ≃ (Fin (k + 1) → G) := by
  refine Equiv.ofBijective (fun z => groupChainCoordinates G z.1 z.2) ⟨?_, ?_⟩
  · rintro ⟨σ, b⟩ ⟨τ, c⟩ he
    change groupChainCoordinates G σ b = groupChainCoordinates G τ c at he
    have hb : b = c := by
      have hh := congrFun he (Fin.last k)
      simpa only [groupChainCoordinates_last] using hh
    refine Prod.ext ?_ hb
    fapply CategoryTheory.Functor.ext
    · intro i
      exact Subsingleton.elim _ _
    · intro i j f
      have hh {x y : SingleObj G} (e : x = y) : (eqToHom e : x ⟶ y) = (1 : G) := by
        subst y
        rfl
      change σ.map f = _
      simp only [SingleObj.comp_as_mul, hh, mul_one, one_mul]
      rw [← groupChainCoordinates_map G σ b f, ← groupChainCoordinates_map G τ c f, he]
  · intro g
    let σ : ComposableArrows (SingleObj G) k := SingleObj.differenceFunctor (fun i => (g i)⁻¹)
    refine ⟨(σ, g (Fin.last k)), ?_⟩
    funext i
    change g (Fin.last k) * ((g (Fin.last k))⁻¹ * (g i)⁻¹⁻¹) = g i
    simp

/-- The free diagram's simplex coordinates, expressed in the genuine native
codiscrete nerve. -/
def freeGroupSimplexEquiv (c : SingleObj G) (k : SimplexCategoryᵒᵖ) :
    (((RelativeNerve.leftAdjointFunctor (C := SingleObj G)).obj (groupNerveIdentity G)).obj c).obj k ≃
      (nerve (Codiscrete G)).obj k :=
  RelativeNerve.LeftAdjointSimplex.equiv.trans
    ((Equiv.sigmaEquivProd (ComposableArrows (SingleObj G) k.unop.len) G).trans
      ((groupChainCoordinatesEquiv G k.unop.len).trans Codiscrete.equivFun.symm))

/-- The literal homogeneous coordinate of a free-diagram simplex. -/
theorem freeGroupSimplexEquiv_coordinate (c : SingleObj G) (k : SimplexCategoryᵒᵖ)
    (s : RelativeNerve.LeftAdjointSimplex (groupNerveIdentity G) c k)
    (i : Fin (k.unop.len + 1)) :
    Codiscrete.equivFun (freeGroupSimplexEquiv G c k s) i = groupChainCoordinates G s.base s.hom i := by
  rcases s with ⟨σ, τ, he, b⟩
  change σ = τ at he
  subst τ
  change Codiscrete.equivFun (Codiscrete.equivFun.symm (groupChainCoordinates G σ (𝟙 _ ≫ b))) i =
    groupChainCoordinates G σ b i
  rw [Equiv.apply_symm_apply, Category.id_comp]

/-- The native homogeneous EG as a diagram on the single-object group category,
with action given by left multiplication in every homogeneous coordinate. -/
@[reducible] def groupEGDiagram : SingleObj G ⥤ SSet.{0} where
  obj _ := nerve (Codiscrete G)
  map a := nerveMap (Codiscrete.functorOfFun (fun x : G => a * x))
  map_id c := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro z
    apply Codiscrete.equivFun.injective
    funext i
    change (1 : G) * (z.obj i).as = _
    exact one_mul _
  map_comp a b := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro z
    apply Codiscrete.equivFun.injective
    funext i
    change (b * a) * (z.obj i).as = b * (a * (z.obj i).as)
    exact mul_assoc _ _ _

/-- Homogeneous coordinates commute with the genuine simplex operators of the
relative-nerve free diagram. -/
theorem freeGroupSimplexEquiv_naturality (c : SingleObj G)
    {k l : SimplexCategoryᵒᵖ} (t : k ⟶ l)
    (s : RelativeNerve.LeftAdjointSimplex (groupNerveIdentity G) c k) :
    freeGroupSimplexEquiv G c l
      (((RelativeNerve.leftAdjointFunctor.obj (groupNerveIdentity G)).obj c).map t s) =
        (nerve (Codiscrete G)).map t (freeGroupSimplexEquiv G c k s) := by
  apply Codiscrete.equivFun.injective
  funext i
  change Codiscrete.equivFun (freeGroupSimplexEquiv G c l (s.restrict t)) i =
    Codiscrete.equivFun (freeGroupSimplexEquiv G c k s) (t.unop.toOrderHom i)
  rw [freeGroupSimplexEquiv_coordinate, freeGroupSimplexEquiv_coordinate]
  change groupChainCoordinates G ((nerve (SingleObj G)).map t s.base)
    (RelativeNerve.LeftAdjointSimplex.lastMap t s.base ≫ s.hom) i =
      groupChainCoordinates G s.base s.hom (t.unop.toOrderHom i)
  have hlast : (show G from RelativeNerve.LeftAdjointSimplex.lastMap t s.base) =
      (show G from s.base.map (homOfLE (Fin.le_last (t.unop.toOrderHom (Fin.last l.unop.len))))) :=
    RelativeNerve.LeftAdjointSimplex.lastMap_eq t s.base
  unfold groupChainCoordinates
  change (s.hom * (show G from RelativeNerve.LeftAdjointSimplex.lastMap t s.base)) *
    s.base.map (homOfLE (show t.unop.toOrderHom i ≤ t.unop.toOrderHom (Fin.last l.unop.len) from
      t.unop.toOrderHom.monotone (Fin.le_last i))) = _
  rw [hlast, mul_assoc]
  congr 1
  rw [← SingleObj.comp_as_mul G, ← s.base.map_comp]
  congr 1

/-- The last-vertex arrow of the free diagram is postcomposed by an indexing
morphism; this is precisely left multiplication of all homogeneous coordinates. -/
theorem freeGroupSimplexEquiv_action {c c' : SingleObj G} (a : c ⟶ c')
    (k : SimplexCategoryᵒᵖ)
    (s : RelativeNerve.LeftAdjointSimplex (groupNerveIdentity G) c k) :
    freeGroupSimplexEquiv G c' k
      (((RelativeNerve.leftAdjointFunctor.obj (groupNerveIdentity G)).map a).app k s) =
        ((groupEGDiagram G).map a).app k (freeGroupSimplexEquiv G c k s) := by
  apply Codiscrete.equivFun.injective
  funext i
  change Codiscrete.equivFun (freeGroupSimplexEquiv G c' k (s.postcomp a)) i =
    a * Codiscrete.equivFun (freeGroupSimplexEquiv G c k s) i
  rw [freeGroupSimplexEquiv_coordinate, freeGroupSimplexEquiv_coordinate]
  exact mul_assoc _ _ _

/-- The actual relative-nerve free diagram over the identity of BG is the
native free homogeneous EG action diagram, including both simplicial and
group-action functoriality. -/
def groupFreeEGIso : RelativeNerve.leftAdjointFunctor.obj (groupNerveIdentity G) ≅ groupEGDiagram G :=
  NatIso.ofComponents (fun c => NatIso.ofComponents
    (fun k => (freeGroupSimplexEquiv G c k).toIso) (by
      intro k l t
      apply ConcreteCategory.hom_ext
      intro s
      exact freeGroupSimplexEquiv_naturality G c t s)) (by
    intro c c' a
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro s
    exact freeGroupSimplexEquiv_action G a k s)

/-- Families of equivariant maps from the native homogeneous group space EG
into a strict simplicial group action, parameterized by standard simplices. -/
def groupEquivariantMappingSpace (F : SingleObj G ⥤ SSet.{0}) : SSet.{0} where
  obj k := {g : (groupEGDiagram G).obj (SingleObj.star G) ⊗ SSet.stdSimplex.obj k.unop ⟶ F.obj (SingleObj.star G) //
    ∀ a : G, ((groupEGDiagram G).map (show SingleObj.star G ⟶ SingleObj.star G from a) ▷
        SSet.stdSimplex.obj k.unop) ≫ g =
      g ≫ F.map (show SingleObj.star G ⟶ SingleObj.star G from a)}
  map t := ↾fun g => ⟨(_ ◁ SSet.stdSimplex.map t.unop) ≫ g.val, by
    intro a
    rw [← whisker_exchange_assoc, g.property, Category.assoc]⟩
  map_id k := by
    apply ConcreteCategory.hom_ext
    intro g
    apply Subtype.ext
    change nerve (Codiscrete G) ◁ SSet.stdSimplex.map (𝟙 k.unop) ≫ g.val = g.val
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro t
    apply Subtype.ext
    let E := (groupEGDiagram G).obj (SingleObj.star G)
    change E ◁ SSet.stdSimplex.map (f ≫ g).unop ≫ t.val =
      E ◁ SSet.stdSimplex.map g.unop ≫ E ◁ SSet.stdSimplex.map f.unop ≫ t.val
    rw [unop_comp, Functor.map_comp, whiskerLeft_comp, Category.assoc]

/-- A map of diagrams from EG tensored with a simplex to `F` is exactly an
equivariant map from that product to its value at the unique group object. -/
def groupEGMappingEquiv (F : SingleObj G ⥤ SSet.{0}) (k : SimplexCategoryᵒᵖ) :
    (simplicialPresheafMappingSpace (groupEGDiagram G) F).obj k ≃
      (groupEquivariantMappingSpace G F).obj k where
  toFun g := ⟨g.app (SingleObj.star G), fun a => g.naturality a⟩
  invFun g := {
    app c := by cases c; exact g.val
    naturality c c' a := by
      cases c
      cases c'
      exact g.property a }
  left_inv g := by
    apply NatTrans.ext
    funext c
    cases c
    rfl
  right_inv g := Subtype.ext rfl

/-- The degreewise equivariant map equivalence is simplicial. -/
def groupEGMappingIso (F : SingleObj G ⥤ SSet.{0}) :
    simplicialPresheafMappingSpace (groupEGDiagram G) F ≅ groupEquivariantMappingSpace G F :=
  NatIso.ofComponents (fun k => (groupEGMappingEquiv G F k).toIso) (by
    intro k l t
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    rfl)

/-- Mapping from the actual relative-nerve free diagram over identity BG
identifies with mapping from the homogeneous resolution. -/
def groupFreeEGMappingIso (F : SingleObj G ⥤ SSet.{0}) :
    simplicialPresheafMappingSpace (RelativeNerve.leftAdjointFunctor.obj (groupNerveIdentity G)) F ≅
      simplicialPresheafMappingSpace (groupEGDiagram G) F where
  hom := simplicialPresheafMappingPrecomp F (groupFreeEGIso G).inv
  inv := simplicialPresheafMappingPrecomp F (groupFreeEGIso G).hom
  hom_inv_id := by
    rw [← simplicialPresheafMappingPrecomp_comp, Iso.hom_inv_id,
      simplicialPresheafMappingPrecomp_id]
  inv_hom_id := by
    rw [← simplicialPresheafMappingPrecomp_comp, Iso.inv_hom_id,
      simplicialPresheafMappingPrecomp_id]

/-- The actual relative-nerve section space over BG is isomorphic to the
conventional homogeneous equivariant mapping model, for every strict group
action. No fibrancy hypothesis is required for this identification. -/
def groupSectionSpaceIso (F : SingleObj G ⥤ SSet.{0}) :
    sectionSpace (relativeNerveProjection F) (𝟙 (nerve (SingleObj G))) ≅
      groupEquivariantMappingSpace G F :=
  (RelativeNerve.leftAdjointMappingSpaceIso (groupNerveIdentity G) F).symm ≪≫
    groupFreeEGMappingIso G F ≪≫ groupEGMappingIso G F

/-- A strict cone on a group action gives constant-in-EG equivariant
families, using its actual maps on the unique indexing object. -/
def groupEquivariantMappingConstant {F : SingleObj G ⥤ SSet.{0}} {A : SSet.{0}}
    (t : (Functor.const (SingleObj G)).obj A ⟶ F) : A ⟶ groupEquivariantMappingSpace G F where
  app k := ↾fun x => ⟨CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm x ≫
    t.app (SingleObj.star G), by
      intro a
      rw [CartesianMonoidalCategory.whiskerRight_snd_assoc]
      have ha := t.naturality (show SingleObj.star G ⟶ SingleObj.star G from a)
      change 𝟙 A ≫ t.app (SingleObj.star G) = t.app (SingleObj.star G) ≫ F.map a at ha
      rw [Category.id_comp] at ha
      simp only [Category.assoc]
      rw [← ha]⟩
  naturality k l f := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change CartesianMonoidalCategory.snd (nerve (Codiscrete G)) (SSet.stdSimplex.obj l.unop) ≫
      SSet.yonedaEquiv.symm (A.map f x) ≫ t.app (SingleObj.star G) =
        (_ ◁ SSet.stdSimplex.map f.unop) ≫ CartesianMonoidalCategory.snd _ _ ≫
          SSet.yonedaEquiv.symm x ≫ t.app (SingleObj.star G)
    have he := SSet.yonedaEquiv_symm_naturality_left f.unop x
    change SSet.stdSimplex.map f.unop ≫ SSet.yonedaEquiv.symm x = SSet.yonedaEquiv.symm (A.map f x) at he
    rw [← he, Category.assoc, CartesianMonoidalCategory.whiskerLeft_snd_assoc]

/-- Constant equivariant families commute with precomposition of their
parameter object. -/
theorem groupEquivariantMappingConstant_precomp {F : SingleObj G ⥤ SSet.{0}} {A A' : SSet.{0}}
    (f : A ⟶ A') (t : (Functor.const (SingleObj G)).obj A' ⟶ F) :
    f ≫ groupEquivariantMappingConstant G t =
      groupEquivariantMappingConstant G ((Functor.const (SingleObj G)).map f ≫ t) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm (f.app k x) ≫ t.app (SingleObj.star G) =
    CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm x ≫ f ≫ t.app (SingleObj.star G)
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]

/-- Postcomposition of equivariant families by a native map of group diagrams. -/
def groupEquivariantMappingPostcomp {F H : SingleObj G ⥤ SSet.{0}} (η : F ⟶ H) :
    groupEquivariantMappingSpace G F ⟶ groupEquivariantMappingSpace G H where
  app k := ↾fun g => ⟨g.val ≫ η.app (SingleObj.star G), by
    intro a
    rw [← Category.assoc, g.property, Category.assoc, η.naturality]
    rfl⟩
  naturality k l t := by
    apply ConcreteCategory.hom_ext
    intro g
    apply Subtype.ext
    exact Category.assoc _ _ _

/-- Constant families commute with actual postcomposition of the group diagrams. -/
theorem groupEquivariantMappingConstant_postcomp {F H : SingleObj G ⥤ SSet.{0}} {A : SSet.{0}}
    (t : (Functor.const (SingleObj G)).obj A ⟶ F) (η : F ⟶ H) :
    groupEquivariantMappingConstant G t ≫ groupEquivariantMappingPostcomp G η =
      groupEquivariantMappingConstant G (t ≫ η) := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (CartesianMonoidalCategory.snd _ _ ≫ SSet.yonedaEquiv.symm x ≫ t.app (SingleObj.star G)) ≫
      η.app (SingleObj.star G) = _
  simp only [Category.assoc]
  rfl

/-- The group free-diagram change of source commutes with postcomposition. -/
theorem groupFreeEGMappingIso_postcomp {F H : SingleObj G ⥤ SSet.{0}} (η : F ⟶ H) :
    simplicialPresheafMappingPostcomp (RelativeNerve.leftAdjointFunctor.obj (groupNerveIdentity G)) η ≫
      (groupFreeEGMappingIso G H).hom =
    (groupFreeEGMappingIso G F).hom ≫ simplicialPresheafMappingPostcomp (groupEGDiagram G) η := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro g
  change presheafTensorMapLeft (groupFreeEGIso G).inv (SSet.stdSimplex.obj k.unop) ≫ (g ≫ η) =
    (presheafTensorMapLeft (groupFreeEGIso G).inv (SSet.stdSimplex.obj k.unop) ≫ g) ≫ η
  exact (Category.assoc _ _ _).symm

/-- Identification of maps of diagrams with equivariant maps is natural under
postcomposition. -/
theorem groupEGMappingIso_postcomp {F H : SingleObj G ⥤ SSet.{0}} (η : F ⟶ H) :
    simplicialPresheafMappingPostcomp (groupEGDiagram G) η ≫ (groupEGMappingIso G H).hom =
      (groupEGMappingIso G F).hom ≫ groupEquivariantMappingPostcomp G η := by
  rfl

/-- The section-space identification carries the actual section
postcomposition to the corresponding map of equivariant families. -/
theorem groupSectionSpaceIso_postcomp {F H : SingleObj G ⥤ SSet.{0}} (η : F ⟶ H) :
    sectionSpacePostcompose (relativeNerveProjection F) (relativeNerveProjection H)
        (relativeNerveMap η) (relativeNerveMap_projection η) (𝟙 (nerve (SingleObj G))) ≫
      (groupSectionSpaceIso G H).hom =
    (groupSectionSpaceIso G F).hom ≫ groupEquivariantMappingPostcomp G η := by
  let X := groupNerveIdentity G
  let i := RelativeNerve.leftAdjointMappingSpaceIso X F
  let j := RelativeNerve.leftAdjointMappingSpaceIso X H
  have hi : sectionSpacePostcompose (relativeNerveProjection F) (relativeNerveProjection H)
      (relativeNerveMap η) (relativeNerveMap_projection η) X.hom ≫ j.inv =
        i.inv ≫ simplicialPresheafMappingPostcomp (RelativeNerve.leftAdjointFunctor.obj X) η := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, j.inv_hom_id, Category.comp_id, Category.assoc,
      RelativeNerve.leftAdjointMappingSpaceIso_postcomp, ← Category.assoc, i.inv_hom_id, Category.id_comp]
  change sectionSpacePostcompose _ _ _ _ _ ≫
      j.inv ≫ (groupFreeEGMappingIso G H).hom ≫ (groupEGMappingIso G H).hom = _
  rw [← Category.assoc, ← Category.assoc, hi]
  simp only [Category.assoc, groupSectionSpaceIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc (simplicialPresheafMappingPostcomp _ η), groupFreeEGMappingIso_postcomp,
    Category.assoc, groupEGMappingIso_postcomp]

local instance : simplicialGeometricWeakEquivalences.{0}.IsMultiplicative := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance : simplicialGeometricWeakEquivalences.{0}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-- A pointwise geometric weak equivalence of strict group diagrams of Kan
complexes induces an equivalence of their actual relative-nerve section
spaces. The underlying map is the native postcomposition of sections. -/
theorem groupSectionSpacePostcompose_weak {F H : SingleObj G ⥤ SSet.{0}}
    (η : F ⟶ H) (hF : ∀ c, (F.obj c).KanComplex) (hH : ∀ c, (H.obj c).KanComplex)
    (hη : ∀ c, simplicialGeometricWeakEquivalences (η.app c)) :
    simplicialGeometricWeakEquivalences (sectionSpacePostcompose (relativeNerveProjection F)
      (relativeNerveProjection H) (relativeNerveMap η) (relativeNerveMap_projection η)
      (𝟙 (nerve (SingleObj G)))) := by
  let P := relativeNerveFunctor.obj F
  let R := relativeNerveFunctor.obj H
  let f : P ⟶ R := relativeNerveFunctor.map η
  have hp : leftFibrations P.hom := leftFibrations_relativeNerveProjection F hF
  have hq : leftFibrations R.hom := leftFibrations_relativeNerveProjection H hH
  have hv (v : (Δ[0] : SSet.{0}) ⟶ nerve (SingleObj G)) :
      HasSimplicialHomotopyInverse (vertexFiberMap P.hom R.hom f.left f.w v) := by
    let c := nerveEquiv (SSet.yonedaEquiv v)
    have he : v = SSet.const (nerveEquiv.symm c) := by
      apply SSet.yonedaEquiv.injective
      change SSet.yonedaEquiv v = nerveEquiv.symm c
      exact (Equiv.symm_apply_apply nerveEquiv _).symm
    rw [he]
    let i := relativeNerveFiberIso F c
    let j := relativeNerveFiberIso H c
    let a := vertexFiberMap (relativeNerveProjection F) (relativeNerveProjection H)
      (relativeNerveMap η) (relativeNerveMap_projection η) (SSet.const (nerveEquiv.symm c))
    change HasSimplicialHomotopyInverse a
    have hn : i.inv ≫ a = η.app c ≫ j.inv := by
      apply pullback.hom_ext
      · dsimp only [a, vertexFiberMap]
        rw [Category.assoc, pullback.lift_fst, Category.assoc]
        change (isPullback_relativeNerveFiber F c).isoPullback.hom ≫
            pullback.fst _ _ ≫ relativeNerveMap η =
          η.app c ≫ (isPullback_relativeNerveFiber H c).isoPullback.hom ≫ pullback.fst _ _
        rw [(isPullback_relativeNerveFiber F c).isoPullback_hom_fst_assoc,
          (isPullback_relativeNerveFiber H c).isoPullback_hom_fst]
        exact (relativeNerveFiberInclusion_naturality η c).symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have ha : simplicialGeometricWeakEquivalences a := by
      apply simplicialGeometricWeakEquivalences.of_precomp i.inv a (simplicialGeometricWeakEquivalences.of_isIso _)
      rw [hn]
      exact simplicialGeometricWeakEquivalences.comp_mem _ _ (hη c)
        (simplicialGeometricWeakEquivalences.of_isIso j.inv)
    let : (F.obj c).KanComplex := hF c
    let : (H.obj c).KanComplex := hH c
    have hi : Fibration i.hom := (fibration_iff _).2 ((fibrations SSet.{0}).of_isIso _)
    have hj : Fibration j.hom := (fibration_iff _).2 ((fibrations SSet.{0}).of_isIso _)
    let : (pullback (relativeNerveProjection F) (SSet.const (nerveEquiv.symm c))).KanComplex :=
      isFibrant_of_fibration i.hom
    let : (pullback (relativeNerveProjection H) (SSet.const (nerveEquiv.symm c))).KanComplex :=
      isFibrant_of_fibration j.hom
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ha)
  obtain ⟨_, _, he⟩ := (sectionEquivalence_of_leftFibrationVertexFibres f hp hq hv) (groupNerveIdentity G)
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse he

end GroupRelativeNerve

end HigherToposTheory
