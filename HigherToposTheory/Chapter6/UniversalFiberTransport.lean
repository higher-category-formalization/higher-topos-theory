module

public import HigherToposTheory.Chapter6.UniversalCartesianTransport
public import HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjectionPasting
import all HigherToposTheory.Chapter6.UniversalCartesianTransport
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjectionPasting
import all HigherToposTheory.Chapter3.MarkedUnstraighteningLabelProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalBaseChangeComposition
import all HigherToposTheory.Chapter3.CoherentStraighteningOriginalBaseChangeConeMap
import all HigherToposTheory.Chapter3.MarkedPointStraighteningQuillen
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.MarkedRefinedComponentCoherence

/-!
# Uniform fiber comparisons for the universal Cartesian fibration

Every object `x` of `Cat∞ᵒᵖ` represents an ∞-category, and the fiber over `x` of the universal
Cartesian fibration is equivalent to it. This file gives a map `universalFiberInclusion x` from the
∞-category to the total space that realizes the equivalence and depends only on `x`. For an edge `e`
of `Cat∞ᵒᵖ` a cylinder over `e` with Cartesian edges joins the inclusions at the two ends of `e`,
composed with the functor that `e` represents
(`exists_cartesianCylinder_universalFiberInclusion`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

local notation "Un" => coherentMarkedUnstraighteningFunctor
local notation "LP" => unstraighteningLabelProjection

section

variable {T S U : SSet.{u}} {B D E : SmallSimplicialCategory.{u}}
  (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
  (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)

private theorem labelProjection_natural {F F' : MarkedSimplicialPresheafDiagram D} (f : F ⟶ F') :
    (LP p i φ ψ h F).left ≫ ((Un ψ).map f).left =
      ((Un φ).map ((restrict i).map f)).left ≫ (LP p i φ ψ h F').left := by
  have hn := congrArg Over.Hom.left
    ((coherentMarkedUnstraighteningPullbackIso p i φ ψ h).inv.naturality f)
  have h₁ (G : MarkedSimplicialPresheafDiagram D) : (LP p i φ ψ h G).left =
      ((coherentMarkedUnstraighteningPullbackIso p i φ ψ h).inv.app G).left ≫
        pullback.fst ((Un ψ).obj G).hom (sharp.map p) := rfl
  rw [h₁, h₁, ← Category.assoc]
  have h₂ := congrArg (· ≫ pullback.fst ((Un ψ).obj F').hom (sharp.map p)) hn
  refine Eq.trans ?_ h₂.symm
  change (_ ≫ _) ≫ _ = (_ ≫ (pullback.lift _ _ _)) ≫ _
  rw [Category.assoc, Category.assoc, pullback.lift_fst]

private theorem labelProjection_isPullback (F : MarkedSimplicialPresheafDiagram D) :
    IsPullback (LP p i φ ψ h F).left ((Un φ).obj ((restrict i).obj F)).hom
      ((Un ψ).obj F).hom (sharp.map p) := by
  let Y := (Un ψ).obj F
  let e := ((coherentMarkedUnstraighteningPullbackIso p i φ ψ h).app F).symm
  let e' := (Over.forget (sharp.obj T)).mapIso e
  have hf : (LP p i φ ψ h F).left ≫ Y.hom = _ ≫ sharp.map p := Over.w (LP p i φ ψ h F)
  exact IsPullback.of_iso_pullback ⟨hf⟩ e' rfl (Over.w e.hom)

variable (q : S ⟶ U) (j : D ⟶ E) (θ : coherentRealization.obj U ⟶ E)
  (g : coherentRealization.map q ≫ θ = ψ ≫ j)

private theorem labelProjection_comp (F : MarkedSimplicialPresheafDiagram E) {r : T ⟶ U}
    (hr : r = p ≫ q) {k : B ⟶ E} (e : k = i ≫ j) (hk : coherentRealization.map r ≫ θ = φ ≫ k) :
    (LP r k φ θ hk F).left =
      ((Un φ).map ((restrictionLabelPastingIso i j e).hom.app F)).left ≫
        (LP p i φ ψ h ((restrict j).obj F)).left ≫ (LP q j ψ θ g F).left := by
  subst hr
  have H := congrArg Over.Hom.left
    (unstraighteningLabelProjection_paste_of_eq p i φ ψ h q j θ g F e hk)
  refine H.trans ?_
  have hd : ((labelPushPastingIso p q).hom.app (nestedLabelSource i φ j F)).left = 𝟙 _ := by
    let h := congrArg (fun L ↦ L.obj (nestedLabelSource i φ j F)) (markedBasePushforward_comp p q)
    change (eqToHom h).left = _
    exact (Over.eqToHom_left h).trans (eqToHom_refl _ _)
  change _ ≫ ((labelPushPastingIso p q).hom.app (nestedLabelSource i φ j F)).left ≫ _ ≫ _ = _
  rw [hd]
  exact congrArg (_ ≫ ·) (Category.id_comp _)

private theorem component_ext' {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} {f g : F ⟶ G}
    (h : ∀ x, component f x = component g x) : f = g := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  exact congrArg MarkedSSet.Hom.hom (h x)

private theorem comp_component' {B : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (g : G ⟶ H) (x : B) :
    component (f ≫ g) x = component f x ≫ component g x :=
  (evaluate x).map_comp f g

/-- A map of diagrams all of whose components are transports along equalities. -/
private def IsTransport {B : SmallSimplicialCategory.{u}} {F G : MarkedSimplicialPresheafDiagram B}
    (f : F ⟶ G) : Prop :=
  ∀ x, ∃ h : F.value x = G.value x, component f x = eqToHom h

private theorem IsTransport.comp {B : SmallSimplicialCategory.{u}}
    {F G H : MarkedSimplicialPresheafDiagram B} {f : F ⟶ G} {g : G ⟶ H} (hf : IsTransport f)
    (hg : IsTransport g) : IsTransport (f ≫ g) := fun x ↦ by
  obtain ⟨h, hf⟩ := hf x
  obtain ⟨h', hg⟩ := hg x
  exact ⟨h.trans h', by rw [comp_component', hf, hg, eqToHom_trans]⟩

private theorem IsTransport.eq {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} {f g : F ⟶ G} (hf : IsTransport f)
    (hg : IsTransport g) : f = g :=
  component_ext' fun x ↦ (hf x).choose_spec.trans (hg x).choose_spec.symm

private theorem IsTransport.restrict {F G : MarkedSimplicialPresheafDiagram D} {f : F ⟶ G}
    (hf : IsTransport f) : IsTransport ((restrict i).map f) := fun x ↦ by
  obtain ⟨h, hf⟩ := hf (i.obj x)
  exact ⟨h, (markedRestrict_component i f x).trans hf⟩

private theorem isTransport_eqToHom {B : SmallSimplicialCategory.{u}}
    {F G : MarkedSimplicialPresheafDiagram B} (h : F = G) : IsTransport (eqToHom h) :=
  fun x ↦ ⟨congrArg (fun J ↦ J.value x) h, component_eqToHom h x⟩

private theorem isTransport_pastingIso {k : B ⟶ E} (e : k = i ≫ j)
    (F : MarkedSimplicialPresheafDiagram E) :
    IsTransport ((restrictionLabelPastingIso i j e).hom.app F) := by
  subst e
  have h : (restrictionLabelPastingIso i j rfl).hom.app F =
      (markedRestrictionCompositionIso j i).hom.app F := Category.id_comp _
  rw [h, markedRestrictionCompositionIso_hom_eqToHom]
  exact isTransport_eqToHom _

/-- The projection over the identity of the base and of the labels. -/
private def identityProjection (h : coherentRealization.map (𝟙 S) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 (coherentRealization.obj S))
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    ((Un (𝟙 _)).obj ((restrict (𝟙 _)).obj F)).left ⟶ ((Un (𝟙 _)).obj F).left :=
  (LP (𝟙 S) (𝟙 _) (𝟙 _) (𝟙 _) h F).left

private theorem identityProjection_comp (h : coherentRealization.map (𝟙 S) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 (coherentRealization.obj S))
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    identityProjection h F = ((Un (𝟙 _)).map ((restrictionLabelPastingIso (𝟙 _) (𝟙 _)
      (Category.comp_id (𝟙 (coherentRealization.obj S))).symm).hom.app F)).left ≫
        identityProjection h ((restrict (𝟙 _)).obj F) ≫ identityProjection h F :=
  labelProjection_comp (𝟙 S) (𝟙 _) (𝟙 _) (𝟙 _) h (𝟙 S) (𝟙 _) (𝟙 _) h F
    (Category.comp_id _).symm (Category.comp_id _).symm h

private theorem isIso_identityProjection (h : coherentRealization.map (𝟙 S) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 (coherentRealization.obj S))
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :
    IsIso (identityProjection h F) := by
  have H := labelProjection_isPullback (𝟙 S) (𝟙 _) (𝟙 _) (𝟙 _) h F
  have : IsIso (sharp.map (𝟙 S)) :=
    (CategoryTheory.Functor.map_id MarkedSSet.sharp S).symm ▸ inferInstance
  exact H.isIso_fst_of_isIso

private theorem identityProjection_natural (h : coherentRealization.map (𝟙 S) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 (coherentRealization.obj S))
    {F F' : MarkedSimplicialPresheafDiagram (coherentRealization.obj S)} (f : F ⟶ F') :
    identityProjection h F ≫ ((Un (𝟙 _)).map f).left =
      ((Un (𝟙 _)).map ((restrict (𝟙 _)).map f)).left ≫ identityProjection h F' :=
  labelProjection_natural (𝟙 S) (𝟙 _) (𝟙 _) (𝟙 _) h f

@[reassoc]
private theorem unstraightening_map_comp_left {B : SmallSimplicialCategory.{u}}
    (φ : coherentRealization.obj T ⟶ B) {F G H : MarkedSimplicialPresheafDiagram B}
    (f : F ⟶ G) (g : G ⟶ H) :
    ((Un φ).map (f ≫ g)).left = ((Un φ).map f).left ≫ ((Un φ).map g).left := by
  rw [Functor.map_comp, Over.comp_left]

private theorem comp_eq_id_of_isIso {C : Type*} [Category C] {X Y Z : C} (a : X ⟶ Y) (P : Y ⟶ X)
    (c r : Y ⟶ Z) (Q : Z ⟶ Y) [IsIso a] [IsIso P] (hc : a ≫ c = a ≫ r) (hP : P = c ≫ Q ≫ P)
    (hN : P ≫ a = r ≫ Q) : a ≫ P = 𝟙 X := by
  have h : (a ≫ P) ≫ a ≫ P = a ≫ P := by
    rw [Category.assoc, reassoc_of% hN, ← reassoc_of% hc, ← hP]
  rw [← cancel_epi (a ≫ P), h, Category.comp_id]

/-- Over the identity of the base and of the labels, the projection is the identity, up to the
identification `ι` of a diagram with its restriction along the identity. -/
private theorem comp_identityProjection (h : coherentRealization.map (𝟙 S) ≫ 𝟙 _ =
      𝟙 _ ≫ 𝟙 (coherentRealization.obj S))
    (F : MarkedSimplicialPresheafDiagram (coherentRealization.obj S))
    (ι : F ⟶ (restrict (𝟙 _)).obj F) [IsIso ι] (hι : IsTransport ι) :
    ((Un (𝟙 _)).map ι).left ≫ identityProjection h F = 𝟙 _ := by
  have := isIso_identityProjection h F
  have hι₁ : IsIso ((Un (𝟙 _)).map ι).left :=
    inferInstanceAs (IsIso ((Over.forget _).map ((Un (𝟙 _)).map ι)))
  have hc := congrArg (fun f ↦ ((Un (𝟙 _)).map f).left)
    ((hι.comp (isTransport_pastingIso (𝟙 _) (𝟙 _) (Category.comp_id _).symm F)).eq
      (hι.comp (hι.restrict (𝟙 _))))
  dsimp only at hc
  rw [unstraightening_map_comp_left, unstraightening_map_comp_left] at hc
  exact comp_eq_id_of_isIso _ _ _ _ _ hc (identityProjection_comp h F)
    (identityProjection_natural h ι)

end

section

variable {T S : SSet.{u}} {D : SmallSimplicialCategory.{u}}

/-- The marked map from `M` to the total space of an unstraightened diagram `F`, over a vertex `x`
of the base, that is given by a map `κ` from the constant diagram `M` to the value of `F` at `x`. -/
private def vertexMap {ψ : coherentRealization.obj S ⟶ D} (x : straighteningBasePoint.{u} ⟶ S)
    {l : coherentRealization.obj straighteningBasePoint.{u} ⟶ D}
    (h : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{u}}
    (κ : markedPointConstantDiagram M ⟶ (restrict l).obj F) : M ⟶ ((Un ψ).obj F).left :=
  markedPointUnitComparison M ≫ ((Un (𝟙 _)).map κ).left ≫ (LP x l (𝟙 _) ψ h F).left

private theorem vertexMap_hom {ψ : coherentRealization.obj S ⟶ D}
    (x : straighteningBasePoint.{u} ⟶ S)
    {l : coherentRealization.obj straighteningBasePoint.{u} ⟶ D}
    (h : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ l) (F : MarkedSimplicialPresheafDiagram D)
    {M : MarkedSSet.{u}} (κ : markedPointConstantDiagram M ⟶ (restrict l).obj F) :
    vertexMap x h F κ ≫ ((Un ψ).obj F).hom =
      MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map x := by
  have h₂ := (labelProjection_isPullback x l (𝟙 _) ψ h F).w
  dsimp only [vertexMap]
  rw [Category.assoc, Category.assoc, h₂, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ MarkedSSet.sharp.map x) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)

private theorem toPoint_label (T : SSet.{u}) :
    coherentRealization.map (stdSimplex.isTerminalObj₀.from T) ≫ 𝟙 _ =
      𝟙 _ ≫ coherentRealization.map (stdSimplex.isTerminalObj₀.from T) :=
  (Category.comp_id _).trans (Category.id_comp _).symm

/-- The constant diagram over the realization of `T`. -/
private abbrev constantOver (T : SSet.{u}) (M : MarkedSSet.{u}) :
    MarkedSimplicialPresheafDiagram (coherentRealization.obj T) :=
  (restrict (coherentRealization.map (stdSimplex.isTerminalObj₀.from T))).obj
    (markedPointConstantDiagram M)

/-- The product `M × T♯` maps to the unstraightening of the constant diagram `M` over `T`. -/
private def constantCylinder (T : SSet.{u}) (M : MarkedSSet.{u}) :
    M ⊗ MarkedSSet.sharp.obj T ⟶ ((Un (𝟙 _)).obj (constantOver T M)).left :=
  (labelProjection_isPullback (stdSimplex.isTerminalObj₀.from T) _ (𝟙 _) (𝟙 _) (toPoint_label T)
    (markedPointConstantDiagram M)).lift (fst _ _ ≫ markedPointUnitComparison M) (snd _ _)
    (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)

private theorem constantCylinder_hom (T : SSet.{u}) (M : MarkedSSet.{u}) :
    constantCylinder T M ≫ ((Un (𝟙 _)).obj (constantOver T M)).hom = snd _ _ :=
  IsPullback.lift_snd _ _ _ _

/-- The inclusion `M ⟶ M × T♯` at a vertex `a` of `T`. -/
private def faceAt (M : MarkedSSet.{u}) (a : straighteningBasePoint.{u} ⟶ T) :
    M ⟶ M ⊗ MarkedSSet.sharp.obj T :=
  lift (𝟙 M) (MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map a)

private theorem faceAt_constantCylinder (M : MarkedSSet.{u}) (a : straighteningBasePoint.{u} ⟶ T)
    {ρ : markedPointConstantDiagram M ⟶
      (restrict (coherentRealization.map a)).obj (constantOver T M)} (hρ : IsTransport ρ)
    (h : coherentRealization.map a ≫ 𝟙 _ = 𝟙 _ ≫ coherentRealization.map a) :
    faceAt M a ≫ constantCylinder T M = vertexMap a h (constantOver T M) ρ := by
  let t := stdSimplex.isTerminalObj₀.from T
  let C := markedPointConstantDiagram M
  let I := 𝟙 (coherentRealization.obj straighteningBasePoint.{u})
  have hat : 𝟙 _ = a ≫ t := stdSimplex.isTerminalObj₀.hom_ext _ _
  have he : I = coherentRealization.map a ≫ coherentRealization.map t := by
    rw [← coherentRealization.map_comp, ← hat, coherentRealization.map_id]
  have hI : coherentRealization.map (𝟙 _) ≫ I = I ≫ I := by rw [coherentRealization.map_id]
  let ι : C ⟶ (restrict I).obj C := eqToHom (restrict_obj_id_eq C).symm
  have H := labelProjection_comp a (coherentRealization.map a) I (𝟙 _) h t
    (coherentRealization.map t) I (toPoint_label T) C hat he hI
  have hρ' := (isTransport_eqToHom (restrict_obj_id_eq C).symm |>.comp
    (isTransport_pastingIso (coherentRealization.map a) (coherentRealization.map t) he C)).eq hρ
  have hid := comp_identityProjection hI C ι (isTransport_eqToHom _)
  refine (labelProjection_isPullback t _ (𝟙 _) (𝟙 _) (toPoint_label T) C).hom_ext ?_ ?_
  · have h₁ : (faceAt M a ≫ constantCylinder T M) ≫
        (LP t (coherentRealization.map t) (𝟙 _) (𝟙 _) (toPoint_label T) C).left =
          markedPointUnitComparison M := by
      rw [Category.assoc]
      refine (congrArg (faceAt M a ≫ ·) (IsPullback.lift_fst _ _ _ _)).trans ?_
      exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
    have h₂ := congrArg (markedPointUnitComparison M ≫ ·) hid
    dsimp only [identityProjection] at h₂
    rw [H, ← unstraightening_map_comp_left_assoc, hρ'] at h₂
    refine h₁.trans ?_
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg (markedPointUnitComparison M ≫ ·) (Category.assoc _ _ _).symm)
    exact (h₂.trans (Category.comp_id _)).symm
  · have h₁ : (faceAt M a ≫ constantCylinder T M) ≫ ((Un (𝟙 _)).obj (constantOver T M)).hom =
        MarkedSSet.isTerminalSharpPoint.from M ≫ MarkedSSet.sharp.map a := by
      rw [Category.assoc, constantCylinder_hom]
      exact lift_snd _ _
    refine h₁.trans ?_
    exact (vertexMap_hom a h (constantOver T M) ρ).symm

/-- A map from the constant diagram `M` over `T` to the restriction of a diagram `F` along a map
`e : T ⟶ S` gives a map from the cylinder `M × T♯` to the total space of `F`. -/
private def cylinderMap {ψ : coherentRealization.obj S ⟶ D} (e : T ⟶ S)
    {l : coherentRealization.obj T ⟶ D} (h : coherentRealization.map e ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{u}}
    (β : constantOver T M ⟶ (restrict l).obj F) :
    M ⊗ MarkedSSet.sharp.obj T ⟶ ((Un ψ).obj F).left :=
  constantCylinder T M ≫ ((Un (𝟙 _)).map β).left ≫ (LP e l (𝟙 _) ψ h F).left

private theorem cylinderMap_hom {ψ : coherentRealization.obj S ⟶ D} (e : T ⟶ S)
    {l : coherentRealization.obj T ⟶ D} (h : coherentRealization.map e ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{u}}
    (β : constantOver T M ⟶ (restrict l).obj F) :
    cylinderMap e h F β ≫ ((Un ψ).obj F).hom = snd _ _ ≫ MarkedSSet.sharp.map e := by
  have h₂ := (labelProjection_isPullback e l (𝟙 _) ψ h F).w
  have h₃ := Over.w ((Un (𝟙 _)).map β)
  dsimp only [cylinderMap]
  rw [Category.assoc, Category.assoc, h₂, reassoc_of% h₃, ← Category.assoc, constantCylinder_hom]

private theorem five_comp {C : Type*} [Category C] {A₀ A₁ A₂ A₃ A₄ A₅ A₆ A₇ : C} (u : A₀ ⟶ A₁)
    (r : A₁ ⟶ A₂) (p : A₂ ⟶ A₃) (b : A₃ ⟶ A₄) (q : A₄ ⟶ A₅) (b' : A₂ ⟶ A₆) (p' : A₆ ⟶ A₄)
    (k : A₁ ⟶ A₇) (c : A₇ ⟶ A₆) (h : p ≫ b = b' ≫ p') (h' : k ≫ c = r ≫ b') :
    (u ≫ r ≫ p) ≫ b ≫ q = u ≫ k ≫ c ≫ p' ≫ q := by
  rw [reassoc_of% h', ← reassoc_of% h, Category.assoc, Category.assoc]

/-- The faces of a cylinder are the vertex maps of the restrictions. -/
private theorem faceAt_cylinderMap {ψ : coherentRealization.obj S ⟶ D} (e : T ⟶ S)
    {l : coherentRealization.obj T ⟶ D} (h : coherentRealization.map e ≫ ψ = 𝟙 _ ≫ l)
    (F : MarkedSimplicialPresheafDiagram D) {M : MarkedSSet.{u}}
    (β : constantOver T M ⟶ (restrict l).obj F) (a : straighteningBasePoint.{u} ⟶ T)
    {x : straighteningBasePoint.{u} ⟶ S} (hx : x = a ≫ e)
    {k : coherentRealization.obj straighteningBasePoint.{u} ⟶ D}
    (hk : k = coherentRealization.map a ≫ l) (h' : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ k)
    {ρ : markedPointConstantDiagram M ⟶
      (restrict (coherentRealization.map a)).obj (constantOver T M)} (hρ : IsTransport ρ)
    (κ : markedPointConstantDiagram M ⟶ (restrict k).obj F)
    (hκ : κ ≫ (restrictionLabelPastingIso (coherentRealization.map a) l hk).hom.app F =
      ρ ≫ (restrict (coherentRealization.map a)).map β) :
    faceAt M a ≫ cylinderMap e h F β = vertexMap x h' F κ := by
  have ha : coherentRealization.map a ≫ 𝟙 _ = 𝟙 _ ≫ coherentRealization.map a :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have H := labelProjection_comp a (coherentRealization.map a) (𝟙 _) (𝟙 _) ha e l ψ h F hx hk h'
  have hN := labelProjection_natural a (coherentRealization.map a) (𝟙 _) (𝟙 _) ha β
  have hκ' := congrArg (fun f ↦ ((Un (𝟙 _)).map f).left) hκ
  dsimp only at hκ'
  rw [unstraightening_map_comp_left, unstraightening_map_comp_left] at hκ'
  dsimp only [cylinderMap]
  rw [← Category.assoc, faceAt_constantCylinder M a hρ ha]
  dsimp only [vertexMap]
  rw [H]
  exact five_comp _ _ _ _ _ _ _ _ _ hN hκ'

end

/-! ### Components -/

section

variable {B D : SmallSimplicialCategory.{u}}

/-- The component of `f` at `x` is `m`, up to transport along equalities. -/
private def HasComponentAt {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G) (x : B)
    {M N : MarkedSSet.{u}} (m : M ⟶ N) : Prop :=
  ∃ (h : F.value x = M) (h' : N = G.value x), component f x = eqToHom h ≫ m ≫ eqToHom h'

private theorem HasComponentAt.eq {F G : MarkedSimplicialPresheafDiagram B} {f g : F ⟶ G} {x : B}
    {M N : MarkedSSet.{u}} {m : M ⟶ N} (hf : HasComponentAt f x m) (hg : HasComponentAt g x m) :
    component f x = component g x := by
  obtain ⟨_, _, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  exact hf.trans hg.symm

private theorem IsTransport.hasComponentAt {F G : MarkedSimplicialPresheafDiagram B} {f : F ⟶ G}
    (hf : IsTransport f) (x : B) {M : MarkedSSet.{u}} (h : F.value x = M) :
    HasComponentAt f x (𝟙 M) := by
  subst h
  obtain ⟨h, hf⟩ := hf x
  exact ⟨rfl, h, by rw [hf, eqToHom_refl, Category.id_comp, Category.id_comp]⟩

private theorem HasComponentAt.comp_isTransport {F G H : MarkedSimplicialPresheafDiagram B}
    {f : F ⟶ G} {g : G ⟶ H} {x : B} {M N : MarkedSSet.{u}} {m : M ⟶ N}
    (hf : HasComponentAt f x m) (hg : IsTransport g) : HasComponentAt (f ≫ g) x m := by
  obtain ⟨h, h', hf⟩ := hf
  obtain ⟨k, hg⟩ := hg x
  exact ⟨h, h'.trans k, by
    rw [comp_component', hf, hg, Category.assoc, Category.assoc, eqToHom_trans]⟩

private theorem IsTransport.comp_hasComponentAt {F G H : MarkedSimplicialPresheafDiagram B}
    {f : F ⟶ G} {g : G ⟶ H} {x : B} {M N : MarkedSSet.{u}} {m : M ⟶ N}
    (hf : IsTransport f) (hg : HasComponentAt g x m) : HasComponentAt (f ≫ g) x m := by
  obtain ⟨h, h', hg⟩ := hg
  obtain ⟨k, hf⟩ := hf x
  exact ⟨k.trans h, h', by rw [comp_component', hf, hg, eqToHom_trans_assoc]⟩

private theorem HasComponentAt.restrict (i : B ⟶ D) {F G : MarkedSimplicialPresheafDiagram D}
    {f : F ⟶ G} {x : B} {M N : MarkedSSet.{u}} {m : M ⟶ N} (hf : HasComponentAt f (i.obj x) m) :
    HasComponentAt ((restrict i).map f) x m := by
  obtain ⟨h, h', hf⟩ := hf
  exact ⟨h, h', (markedRestrict_component i f x).trans hf⟩

private theorem point_ext {F G : MarkedSimplicialPresheafDiagram
      (coherentRealization.obj straighteningBasePoint.{u})} {f g : F ⟶ G}
    {M N : MarkedSSet.{u}} {m : M ⟶ N} (hf : HasComponentAt f straighteningPointObject m)
    (hg : HasComponentAt g straighteningPointObject m) : f = g :=
  component_ext' fun x ↦ by
    obtain rfl := pointObject_unique x
    exact hf.eq hg

private theorem hasComponentAt_constantMap {M N : MarkedSSet.{u}} (m : M ⟶ N)
    (x : coherentRealization.obj straighteningBasePoint.{u}) :
    HasComponentAt (markedPointConstantDiagramMap m) x m :=
  ⟨rfl, rfl, (MarkedSSet.hom_ext (pointConstantMap_component m x)).trans
    ((Category.id_comp _).trans (Category.comp_id _)).symm⟩

private theorem IsTransport.inv {F G : MarkedSimplicialPresheafDiagram B} (e : F ≅ G)
    (h : IsTransport e.hom) : IsTransport e.inv := fun x ↦ by
  obtain ⟨h, hx⟩ := h x
  refine ⟨h.symm, ?_⟩
  have := (comp_component' e.hom e.inv x).symm.trans
    ((congrArg (component · x) e.hom_inv_id).trans ((evaluate x).map_id F))
  rw [hx] at this
  rw [← cancel_epi (eqToHom h), this, eqToHom_trans, eqToHom_refl]
  rfl

private theorem isTransport_pointDiagramIsoConst (F : MarkedSimplicialPresheafDiagram
      (coherentRealization.obj straighteningBasePoint.{u})) :
    IsTransport (pointDiagramIsoConst F).hom := fun x ↦ by
  refine ⟨congrArg F.value (pointObject_unique x), MarkedSSet.hom_ext ?_⟩
  refine (pointEvaluationAssemble_component (𝟙 (F.value straighteningPointObject)) x).trans ?_
  exact congrArg MarkedSSet.Hom.hom (Category.comp_id _)

end

/-! ### The universal Cartesian fibration -/

section

private abbrev ambientLabel :=
  coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}

/-- The ∞-category which a vertex of the opposite classifier represents, as a marked simplicial
set. -/
private abbrev vertexValue (x : straighteningBasePoint.{u + 1} ⟶ ambientOppositeCatInfinity.{u}) :
    MarkedSSet.{u + 1} :=
  ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u}
    (SSet.yonedaEquiv x))

private theorem vertexDiagram_eq
    (x : straighteningBasePoint.{u + 1} ⟶ ambientOppositeCatInfinity.{u}) :
    markedPointConstantDiagram (vertexValue x) = markedPointConstantDiagram
      (((restrict (coherentRealization.map x ≫ ambientLabel.{u})).obj
        ambientMarkedEvaluation.{u}).value straighteningPointObject) :=
  (congrArg markedPointConstantDiagram (congrArg ambientMarkedValue (label_point_obj x))).symm

/-- The evaluation diagram at a vertex `x` is constant with value the ∞-category that `x`
represents. -/
private def vertexDiagramIso
    (x : straighteningBasePoint.{u + 1} ⟶ ambientOppositeCatInfinity.{u}) :
    markedPointConstantDiagram (vertexValue x) ≅
      (restrict (coherentRealization.map x ≫ ambientLabel.{u})).obj ambientMarkedEvaluation.{u} :=
  eqToIso (vertexDiagram_eq x) ≪≫
    (pointDiagramIsoConst ((restrict (coherentRealization.map x ≫ ambientLabel.{u})).obj
      ambientMarkedEvaluation.{u})).symm

private theorem isTransport_vertexDiagramIso
    (x : straighteningBasePoint.{u + 1} ⟶ ambientOppositeCatInfinity.{u}) :
    IsTransport (vertexDiagramIso x).hom :=
  (isTransport_eqToHom (vertexDiagram_eq x)).comp ((isTransport_pointDiagramIsoConst _).inv _)

private theorem label_id_comp {T S : SSet.{u + 1}} {D : SmallSimplicialCategory.{u + 1}}
    (e : T ⟶ S) (ψ : coherentRealization.obj S ⟶ D) :
    coherentRealization.map e ≫ ψ = 𝟙 _ ≫ coherentRealization.map e ≫ ψ :=
  (Category.id_comp _).symm

/-- The marked map from the ∞-category that a vertex `x` represents to the total space of the
universal Cartesian fibration. -/
private def universalVertexMap
    (x : straighteningBasePoint.{u + 1} ⟶ ambientOppositeCatInfinity.{u}) :
    vertexValue x ⟶ ambientMarkedUniversalProjection.{u}.left :=
  vertexMap x (label_id_comp x _) ambientMarkedEvaluation.{u} (vertexDiagramIso x).hom

private theorem vertexMap_constantMap {S : SSet.{u}} {D : SmallSimplicialCategory.{u}}
    {ψ : coherentRealization.obj S ⟶ D}
    (x : straighteningBasePoint.{u} ⟶ S)
    {l : coherentRealization.obj straighteningBasePoint.{u} ⟶ D}
    (h : coherentRealization.map x ≫ ψ = 𝟙 _ ≫ l) (F : MarkedSimplicialPresheafDiagram D)
    {M N : MarkedSSet.{u}} (f : M ⟶ N) (κ : markedPointConstantDiagram N ⟶ (restrict l).obj F) :
    vertexMap x h F (markedPointConstantDiagramMap f ≫ κ) = f ≫ vertexMap x h F κ := by
  have hn := markedPointUnitComparison_naturality f
  have hf : markedPointUnstraighteningFunctor.map f =
      ((Un (𝟙 _)).map (markedPointConstantDiagramMap f)).left := rfl
  dsimp only [vertexMap]
  rw [unstraightening_map_comp_left, Category.assoc, reassoc_of% hn, hf]

/-- The vertex `i` of the interval. -/
private abbrev intervalVertex (i : Fin 2) : straighteningBasePoint.{u} ⟶ (Δ[1] : SSet.{u}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm i)

private theorem intervalVertex_obj (i : Fin 2) :
    (coherentRealizationStdSimplexIso.app ⦋1⦌).hom.obj
        ((coherentRealization.map (intervalVertex.{u} i)).obj straighteningPointObject) =
      if i = 0 then coherentIntervalSource else coherentIntervalTarget := by
  have hj : ((coherentRealizationStdSimplexIso.app ⦋1⦌).hom.obj
      ((coherentRealization.map (intervalVertex.{u} i)).obj straighteningPointObject)).as.down =
        i := by
    have hObj := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
      ((coherentRealization.map (intervalVertex.{u} i)).obj straighteningPointObject)
    have h0 : (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}))
        (stdSimplex.obj₀Equiv.symm 0) = straighteningPointObject := pointObject_unique _
    have hPtV : (coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u}))
        ((coherentRealization.map (intervalVertex.{u} i)).obj straighteningPointObject) =
        stdSimplex.obj₀Equiv.symm i := by
      rw [← h0]
      change (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u}) ≫
        (coherentRealization ⋙ simplicialCategoryObjects).map (intervalVertex.{u} i) ≫
        coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u})) _ = _
      rw [← Category.assoc, ← coherentRealizationObjectsIso.inv.naturality,
        Category.assoc, coherentRealizationObjectsIso.inv_hom_id_app]
      rfl
    rw [hPtV] at hObj
    exact SimplexCategory.congr_toOrderHom_apply
      (stdSimplex.objEquiv.symm.injective hObj.symm) 0
  generalize (coherentRealizationStdSimplexIso.app ⦋1⦌).hom.obj
    ((coherentRealization.map (intervalVertex.{u} i)).obj straighteningPointObject) = j at hj ⊢
  obtain ⟨⟨d⟩⟩ := j
  dsimp only at hj
  subst hj
  fin_cases d <;> rfl

section

variable (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u})

private theorem edgeLabel_eq : (coherentRealizationStdSimplexIso.app ⦋1⦌).hom ≫
    (SSet.yonedaEquiv e : cosimplicialThickening.{u + 1}.obj ⦋1⦌ ⟶ _) =
      coherentRealization.map e ≫ ambientLabel.{u} := by
  have h := label_edge_eq_thickening e
  rw [← h]
  exact (coherentRealizationStdSimplexIso.app ⦋1⦌).hom_inv_id_assoc _

/-- The map from the constant diagram at the target of `e` to the evaluation diagram along `e`. -/
private def edgeDiagramMap :
    constantOver (Δ[1] : SSet.{u + 1}) (vertexValue (edgeEndpointPoint e 1)) ⟶
      (restrict (coherentRealization.map e ≫ ambientLabel.{u})).obj ambientMarkedEvaluation.{u} :=
  (restrict (coherentRealizationStdSimplexIso.app ⦋1⦌).hom).map (edgeThickeningDiagramHom e) ≫
    eqToHom ((restrict_obj_comp_eq _ _ _).trans
      (congrArg (fun l ↦ (restrict l).obj ambientMarkedEvaluation.{u}) (edgeLabel_eq e)))

/-- The marked functor that an edge of the opposite classifier represents. -/
private def edgeMarkedMap :
    vertexValue (edgeEndpointPoint e 1) ⟶ vertexValue (edgeEndpointPoint e 0) :=
  haveI := (quasicategory_ulift_iff (ambientOppositeEdgeSource e).1).2
    (ambientOppositeEdgeSource e).2
  haveI := (quasicategory_ulift_iff (ambientOppositeEdgeTarget e).1).2
    (ambientOppositeEdgeTarget e).2
  naturalOverPointMap ((SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e))

private theorem hasComponentAt_edgeDiagramMap_one :
    HasComponentAt (edgeDiagramMap e)
      ((coherentRealization.map (intervalVertex 1)).obj straighteningPointObject)
      (𝟙 (vertexValue (edgeEndpointPoint e 1))) := by
  refine HasComponentAt.comp_isTransport (HasComponentAt.restrict _ ?_) (isTransport_eqToHom _)
  rw [intervalVertex_obj]
  exact ⟨rfl, _, (edgeThickeningDiagramHom_component_target e).trans
    ((Category.id_comp _).trans (Category.id_comp _)).symm⟩

private theorem hasComponentAt_edgeDiagramMap_zero :
    HasComponentAt (edgeDiagramMap e)
      ((coherentRealization.map (intervalVertex 0)).obj straighteningPointObject)
      (edgeMarkedMap e) := by
  refine HasComponentAt.comp_isTransport (HasComponentAt.restrict _ ?_) (isTransport_eqToHom _)
  rw [intervalVertex_obj]
  exact ⟨rfl, _, (edgeThickeningDiagramHom_component_source e).trans (Category.id_comp _).symm⟩

private theorem exists_isTransport_constantOver {T : SSet.{u}} (a : straighteningBasePoint.{u} ⟶ T)
    (M : MarkedSSet.{u}) : ∃ ρ : markedPointConstantDiagram M ⟶
      (restrict (coherentRealization.map a)).obj (constantOver T M), IsTransport ρ := by
  let t := stdSimplex.isTerminalObj₀.from T
  have he : 𝟙 _ = coherentRealization.map a ≫ coherentRealization.map t := by
    rw [← coherentRealization.map_comp, ← coherentRealization.map_id]
    exact congrArg _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  exact ⟨_, (isTransport_eqToHom (restrict_obj_id_eq (markedPointConstantDiagram M)).symm).comp
    (isTransport_pastingIso (coherentRealization.map a) (coherentRealization.map t) he _)⟩

/-- The marked cylinder over an edge `e` in the total space of the universal Cartesian fibration. -/
private def edgeCylinder :
    vertexValue (edgeEndpointPoint e 1) ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) ⟶
      ambientMarkedUniversalProjection.{u}.left :=
  cylinderMap e (label_id_comp e _) ambientMarkedEvaluation.{u} (edgeDiagramMap e)

private theorem edgeEndpointPoint_eq_comp (i : Fin 2) :
    edgeEndpointPoint e i = intervalVertex i ≫ e := (SSet.const_comp _ _).symm

private theorem endpointLabel_eq (i : Fin 2) :
    coherentRealization.map (edgeEndpointPoint e i) ≫ ambientLabel.{u} =
      coherentRealization.map (intervalVertex i) ≫ coherentRealization.map e ≫
        ambientLabel.{u} := by
  rw [edgeEndpointPoint_eq_comp, coherentRealization.map_comp, Category.assoc]

private theorem faceAt_edgeCylinder_one :
    faceAt _ (intervalVertex 1) ≫ edgeCylinder e = universalVertexMap (edgeEndpointPoint e 1) := by
  obtain ⟨ρ, hρ⟩ := exists_isTransport_constantOver (intervalVertex 1)
    (vertexValue (edgeEndpointPoint e 1))
  refine faceAt_cylinderMap e _ _ _ _ (edgeEndpointPoint_eq_comp e 1) (endpointLabel_eq e 1) _
    hρ _ (point_ext (m := 𝟙 (vertexValue (edgeEndpointPoint e 1))) ?_ ?_)
  · exact ((isTransport_vertexDiagramIso _).hasComponentAt _ rfl).comp_isTransport
      (isTransport_pastingIso _ _ _ _)
  · exact hρ.comp_hasComponentAt ((hasComponentAt_edgeDiagramMap_one e).restrict _)

private theorem faceAt_edgeCylinder_zero :
    faceAt _ (intervalVertex 0) ≫ edgeCylinder e =
      edgeMarkedMap e ≫ universalVertexMap (edgeEndpointPoint e 0) := by
  obtain ⟨ρ, hρ⟩ := exists_isTransport_constantOver (intervalVertex 0)
    (vertexValue (edgeEndpointPoint e 1))
  dsimp only [universalVertexMap]
  rw [← vertexMap_constantMap]
  refine faceAt_cylinderMap e _ _ _ _ (edgeEndpointPoint_eq_comp e 0) (endpointLabel_eq e 0) _
    hρ _ (point_ext (m := edgeMarkedMap e) ?_ ?_)
  · exact ((hasComponentAt_constantMap (edgeMarkedMap e) _).comp_isTransport
      (isTransport_vertexDiagramIso _)).comp_isTransport (isTransport_pastingIso _ _ _ _)
  · exact hρ.comp_hasComponentAt ((hasComponentAt_edgeDiagramMap_zero e).restrict _)

end

/-- The map from the ∞-category that a vertex `x` of `ambientOppositeCatInfinity` represents to the
total space of the universal Cartesian fibration. It lies over `x`. -/
def universalFiberInclusion (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (coherentNerveVertexEquiv
      ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)).unop.1 ⟶
        ambientUniversalProjection.{u}.left :=
  (universalVertexMap x).hom

/-- The map `universalFiberInclusion x` lies over `x`. -/
theorem universalFiberInclusion_comp
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    universalFiberInclusion x ≫ ambientUniversalProjection.{u}.hom =
      stdSimplex.isTerminalObj₀.from _ ≫ x :=
  (congrArg MarkedSSet.Hom.hom (vertexMap_hom x _ _ _)).trans
    (congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _))

/-- The map `universalFiberInclusion x` identifies the ∞-category that `x` represents with the
fiber of the universal Cartesian fibration over `x`. -/
theorem categoricalEquivalences_lift_universalFiberInclusion
    (x : (Δ[0] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    categoricalEquivalences (pullback.lift (universalFiberInclusion x)
      (stdSimplex.isTerminalObj₀.from _) (universalFiberInclusion_comp x)) := by
  let C := (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u} (SSet.yonedaEquiv x)).unop
  have hQ : ((SSet.uliftFunctor.{u + 1, u}).obj C.1).Quasicategory :=
    (quasicategory_ulift_iff C.1).2 C.2
  have hP := (labelProjection_isPullback x (coherentRealization.map x ≫ ambientLabel.{u}) (𝟙 _)
    ambientLabel.{u} (label_id_comp x _) ambientMarkedEvaluation.{u}).map MarkedSSet.forget
  let a := (markedPointUnitComparison (vertexValue x)).hom
  let b := ((Un (𝟙 _)).map (vertexDiagramIso x).hom).left.hom
  have hb : IsIso b := inferInstanceAs (IsIso (MarkedSSet.forget.map ((Over.forget _).map
    ((Un (𝟙 _)).map (vertexDiagramIso x).hom))))
  have h : pullback.lift (universalFiberInclusion x) (stdSimplex.isTerminalObj₀.from _)
      (universalFiberInclusion_comp x) = a ≫ b ≫ hP.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, Category.assoc]
      exact congrArg (a ≫ b ≫ ·) hP.isoPullback_hom_fst.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h]
  exact categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_markedPointUnitComparison_hom _)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.of_isIso _))

/-- **The universal Cartesian fibration along an edge.** Let `e` be an edge of
`ambientOppositeCatInfinity`. The functor that `e` represents and the maps `universalFiberInclusion`
at the two ends of `e` are the faces of a cylinder over `e` with Cartesian edges. -/
theorem exists_cartesianCylinder_universalFiberInclusion
    (e : (Δ[1] : SSet.{u + 1}) ⟶ ambientOppositeCatInfinity.{u}) :
    ∃ H : (SSet.uliftFunctor.{u + 1, u}).obj (ambientOppositeEdgeTarget e).1 ⊗
        (Δ[1] : SSet.{u + 1}) ⟶ ambientUniversalProjection.{u}.left,
      H ≫ ambientUniversalProjection.{u}.hom = snd _ _ ≫ e ∧
      (∀ x, IsCartesianEdge ambientUniversalProjection.{u}.hom
        (IntervalCorrespondence.intervalEdge x ≫ H)) ∧
      IntervalCorrespondence.intervalFace _ 1 ≫ H =
        universalFiberInclusion (edgeEndpointPoint e 1) ∧
      IntervalCorrespondence.intervalFace _ 0 ≫ H =
        (SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e) ≫
          universalFiberInclusion (edgeEndpointPoint e 0) := by
  let M := vertexValue (edgeEndpointPoint e 1)
  have hface (i : Fin 2) : IntervalCorrespondence.intervalFace M.obj i =
      (faceAt M (intervalVertex i)).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace, faceAt]
    · simp [IntervalCorrespondence.intervalFace, SSet.comp_const, faceAt]
  refine ⟨(edgeCylinder e).hom, congrArg MarkedSSet.Hom.hom (cylinderMap_hom e _ _ _),
    fun x ↦ ?_, ?_, ?_⟩
  · let ix : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) ⟶
        M ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 1}) :=
      { hom := IntervalCorrespondence.intervalEdge x
        map_mem := fun {a} _ ↦ by
          change (a ≫ IntervalCorrespondence.intervalEdge x ≫ fst _ _ ∈ M.marked) ∧ True
          refine ⟨?_, trivial⟩
          have hf : a ≫ IntervalCorrespondence.intervalEdge x ≫ fst M.obj (Δ[1] : SSet.{u + 1}) =
              SSet.const x :=
            (congrArg (a ≫ ·) (lift_fst _ _)).trans (SSet.comp_const _ _)
          exact (congrArg (· ∈ M.marked) hf).mpr (M.const_mem x) }
    have hMark : IntervalCorrespondence.intervalEdge x ≫ (edgeCylinder e).hom ∈
        ambientMarkedUniversalProjection.{u}.left.marked := by
      simpa only [Category.id_comp, MarkedSSet.comp_hom] using
        (ix ≫ edgeCylinder e).map_mem (e := 𝟙 (Δ[1] : SSet.{u + 1})) trivial
    have hMem : ∀ {M N : MarkedSSet.{u + 1}} (h : M = N) {k : (Δ[1] : SSet.{u + 1}) ⟶ M.obj},
        k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
      rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
    have h := hMem ambientMarkedUniversalProjection_eq_natural.{u} hMark
    simp only [eqToHom_refl, Category.comp_id] at h
    exact h
  · exact (congrArg (· ≫ (edgeCylinder e).hom) (hface 1)).trans
      (congrArg MarkedSSet.Hom.hom (faceAt_edgeCylinder_one e))
  · exact (congrArg (· ≫ (edgeCylinder e).hom) (hface 0)).trans
      (congrArg MarkedSSet.Hom.hom (faceAt_edgeCylinder_zero e))

end

end

end HigherToposTheory
