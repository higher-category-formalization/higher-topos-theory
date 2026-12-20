module
public import HigherToposTheory.Chapter3.CartesianTrivialFibrations
public import HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter2.CovariantModelStructure
import HigherToposTheory.Chapter3.MarkedCofibrationGenerators
import all HigherToposTheory.Chapter3.MarkedCoherentUnstraightening
import HigherToposTheory.Chapter5.CoherentBoundaryAttachment
import LeanFormalizations.CompleteSegalSpaces.Reedy
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import all LeanFormalizations.Quasicategories.SimplicialWalkingArrow
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.LiftingProperties.Over
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Marked straightening preserves cofibrations

HTT Proposition 3.2.1.7 (April 9, 2017, printed p. 172,
[PDF p. 190](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=190)).

The flat boundary lifting problem transposes to a map of coherent cones with the
base and apex prescribed. The realized simplex boundary attaches a cube along its
boundary. In the correspondence of a diagram, lifting that attachment uses the
original transformation component on a forward Hom. For the change of marking on
the interval, the counit tests the joined edge at its original label. An objectwise
trivial fibration reflects this mark, so the lift also respects the new marking.
Weak saturation of the marked generators gives the lift for the original map.
-/

open CategoryTheory Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.Quasicategories.SimplicialWalkingArrow
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)

set_option backward.isDefEq.respectTransparency false in
private theorem walkingArrow_lift {C D : SmallSimplicialCategory.{u}} (p : C ⟶ D)
    (hp : ∀ x y, (monomorphisms SSet.{u}).rlp (p.map x y))
    {K L : SSet.{u}} (i : K ⟶ L) [Mono i] :
    HasLiftingProperty (walkingSimplicialArrow.map i) p := by
  refine ⟨fun {a b} sq ↦ ?_⟩
  let x := a.obj (source (K := K))
  let y := a.obj (target (K := K))
  have hx : b.obj (source (K := L)) = p.obj x :=
    congrArg (fun F : asSCat K ⟶ D ↦ F.obj (source (K := K))) sq.w.symm
  have hy : b.obj (target (K := L)) = p.obj y :=
    congrArg (fun F : asSCat K ⟶ D ↦ F.obj (target (K := K))) sq.w.symm
  let A : MarkedEnrichedFunctor (A := asSCat K) (source (K := K)) (target (K := K)) x y := ⟨a, rfl, rfl⟩
  let B : MarkedEnrichedFunctor (A := asSCat L) (source (K := L)) (target (K := L)) (p.obj x) (p.obj y) := ⟨b, hx, hy⟩
  have h : (markedFunctorEquiv K x y A) ≫ p.map x y =
      i ≫ markedFunctorEquiv L (p.obj x) (p.obj y) B := by
    rw [← markedFunctorEquiv_precomp i _ _ B]
    change homMap a rfl rfl ≫ p.map x y =
      homMap (walkingSimplicialArrow.map i ≫ b) (a := source (K := K)) (b := target (K := K)) hx hy
    simpa only [homMap, eqToHom_refl, Category.comp_id] using
      (homMap_comp sq.w (a := source (K := K)) (b := target (K := K)) (c := x) (d := y)
        rfl rfl rfl rfl hx hy)
  let s := CommSq.mk h
  let := hp x y i (inferInstanceAs (Mono i))
  let lift := (markedFunctorEquiv L x y).symm s.lift
  refine CommSq.HasLift.mk' ⟨lift.val, ?_, ?_⟩
  · let pre : MarkedEnrichedFunctor (A := asSCat K) (source (K := K)) (target (K := K)) x y :=
      ⟨walkingSimplicialArrow.map i ≫ lift.val, lift.property.1, lift.property.2⟩
    suffices pre = A from congrArg Subtype.val this
    apply (markedFunctorEquiv K x y).injective
    rw [show markedFunctorEquiv K x y pre = i ≫ markedFunctorEquiv L x y lift from
        markedFunctorEquiv_precomp i x y lift, Equiv.apply_symm_apply]
    exact s.fac_left
  · let post : MarkedEnrichedFunctor (A := asSCat L) .source .target (p.obj x) (p.obj y) :=
      ⟨lift.val ≫ p, congrArg p.obj lift.property.1, congrArg p.obj lift.property.2⟩
    suffices post = B from congrArg Subtype.val this
    apply (markedFunctorEquiv L (p.obj x) (p.obj y)).injective
    have hpost : markedFunctorEquiv L (p.obj x) (p.obj y) post =
        markedFunctorEquiv L x y lift ≫ p.map x y := by
      rw [markedFunctorEquiv_apply, markedFunctorEquiv_apply]
      exact (homMap_comp (F := lift.val) (G := p) (H := post.val) rfl
        lift.property.1 lift.property.2 rfl rfl post.property.1 post.property.2).symm.trans
        (congrArg (homMap lift.val lift.property.1 lift.property.2 ≫ ·) (Category.comp_id _))
    rw [hpost, Equiv.apply_symm_apply]
    exact s.fac_right

set_option backward.isDefEq.respectTransparency false in
private theorem nerve_rlp {C D : SmallSimplicialCategory.{u}} (p : C ⟶ D)
    (hobj : Function.Surjective p.obj)
    (hp : ∀ x y, (monomorphisms SSet.{u}).rlp (p.map x y)) :
    (monomorphisms SSet.{u}).rlp (simplicialNerveFunctor.map p) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero =>
    refine ⟨fun {a b} sq ↦ ?_⟩
    obtain ⟨x, hx⟩ := hobj (coherentNerveVertexEquiv D (SSet.yonedaEquiv b))
    let v := (coherentNerveVertexEquiv C).symm x
    refine CommSq.HasLift.mk' ⟨SSet.yonedaEquiv.symm v,
      (LeanFormalizations.CompleteSegalSpaces.initialBoundaryZero).hom_ext _ _, ?_⟩
    apply SSet.yonedaEquiv.injective
    apply (coherentNerveVertexEquiv D).injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, coherentNerveVertexEquiv_naturality,
      Equiv.apply_symm_apply]
    exact hx
  | succ n =>
    apply (coherentRealizationAdjunction.hasLiftingProperty_iff _ p).1
    let po := CoherentBoundaryAttachment.isPushout_realizedBoundaryCubeAttachment.{u} n
    refine ⟨fun {a b} sq ↦ ?_⟩
    let k := walkingSimplicialArrow.map (simplicialCubeBoundary.{u} n).ι
    let a₀ := walkingSimplicialArrow.map (RealizedCoherentBoundary.boundaryHomIso n).inv ≫
      CoherentBoundaryAttachment.boundaryAttachment n
    let b₀ := walkingSimplicialArrow.map (RealizedCoherentBoundary.simplexHomIso n).inv ≫
      CoherentBoundaryAttachment.simplexAttachment n
    let s : CommSq (a₀ ≫ a) k p (b₀ ≫ b) := ⟨by
      calc
        (a₀ ≫ a) ≫ p = a₀ ≫ (a ≫ p) := Category.assoc _ _ _
        _ = a₀ ≫ (RealizedCoherentBoundary.inclusion n ≫ b) := congrArg (a₀ ≫ ·) sq.w
        _ = (a₀ ≫ RealizedCoherentBoundary.inclusion n) ≫ b := (Category.assoc _ _ _).symm
        _ = (k ≫ b₀) ≫ b := congrArg (· ≫ b) po.w.symm
        _ = k ≫ (b₀ ≫ b) := Category.assoc _ _ _⟩
    have h := walkingArrow_lift p hp (simplicialCubeBoundary n).ι
    let := h.sq_hasLift s
    refine CommSq.HasLift.mk' ⟨po.desc s.lift a s.fac_left, po.inr_desc _ _ _, ?_⟩
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, s.fac_right]
    · rw [← Category.assoc, po.inr_desc, sq.w]


open SimplicialPresheaf.Correspondence

variable {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}

set_option backward.isDefEq.respectTransparency false in
private theorem correspondence_rlp {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (ha : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a x)) :
    (monomorphisms SSet.{u}).rlp (simplicialNerveFunctor.map (map a)) := by
  refine nerve_rlp (map a) (fun x ↦ ⟨x, rfl⟩) ?_
  intro x y
  cases x <;> cases y
  case some.none x => exact ha x
  all_goals exact MorphismProperty.of_isIso _ (𝟙 _)

set_option backward.isDefEq.respectTransparency false in
private theorem join_exists_lift {U V C D : SSet.{u}} (i : U ⟶ V) [Mono i]
    (q : C ⟶ D) (hq : (monomorphisms SSet.{u}).rlp q)
    (a : simplicialJoin U (Δ[0] : SSet.{u}) ⟶ C)
    (b : simplicialJoin V (Δ[0] : SSet.{u}) ⟶ D) (c : V ⟶ C)
    (h₁ : simplicialJoinInl U Δ[0] ≫ a = i ≫ c)
    (h₂ : c ≫ q = simplicialJoinInl V Δ[0] ≫ b)
    (h₃ : a ≫ q = simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ b) :
    ∃ l : simplicialJoin V (Δ[0] : SSet.{u}) ⟶ C,
      simplicialJoinInl V Δ[0] ≫ l = c ∧
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ l = a ∧ l ≫ q = b := by
  let E : SSet.{u} := (⊥ : (Δ[0] : SSet.{u}).Subcomplex)
  let k : E ⟶ (Δ[0] : SSet.{u}) := (⊥ : (Δ[0] : SSet.{u}).Subcomplex).ι
  let L := fun X ↦ simplicialJoinRightUnitIso
    (show IsInitial E from Subcomplex.isInitialBot) X
  have hL (X : SSet.{u}) : (L X).hom = simplicialJoinInl X E :=
    simplicialJoinRightUnitIso_hom Subcomplex.isInitialBot X
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor) i k
  let c' := (L V).inv ≫ c
  have hj (W : SSet.{u}) : (L W).hom ≫ simplicialJoinBifunctor.map (𝟙 W ×ₘ k) =
      simplicialJoinInl W Δ[0] := by
    rw [hL, simplicialJoinInl_naturality, Category.id_comp]
  have hw : simplicialJoinBifunctor.map (i ×ₘ 𝟙 E) ≫ c' =
      simplicialJoinBifunctor.map (𝟙 U ×ₘ k) ≫ a := by
    apply (cancel_epi (L U).hom).1
    have hn : (L U).hom ≫ simplicialJoinBifunctor.map (i ×ₘ 𝟙 E) = i ≫ (L V).hom := by
      rw [hL, hL, simplicialJoinInl_naturality]
    rw [← Category.assoc, hn, Category.assoc, ← Category.assoc (L U).hom, hj, h₁]
    simp only [c', Iso.hom_inv_id_assoc]
  have hc : c' ≫ q = simplicialJoinBifunctor.map (𝟙 V ×ₘ k) ≫ b := by
    apply (cancel_epi (L V).hom).1
    rw [← Category.assoc (L V).hom _ b, hj]
    simpa only [c', Category.assoc, Iso.hom_inv_id_assoc] using h₂
  let f := P.isPushout.desc c' a hw
  let sq : CommSq f P.ι q b := ⟨by
    apply P.isPushout.hom_ext
    · rw [← Category.assoc, P.isPushout.inl_desc, hc, ← Category.assoc, P.inl_ι]
      rfl
    · rw [← Category.assoc, P.isPushout.inr_desc, h₃, ← Category.assoc, P.inr_ι]
      rfl⟩
  let := (hq P.ι (mono_of_isPushout_join i k P.isPushout.flip P.inr_ι P.inl_ι)).sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · have he : simplicialJoinInl V Δ[0] = (L V).hom ≫ P.inl ≫ P.ι :=
      (hj V).symm.trans (congrArg ((L V).hom ≫ ·) P.inl_ι.symm)
    rw [he, Category.assoc, Category.assoc, sq.fac_left, P.isPushout.inl_desc]
    simp only [c', Iso.hom_inv_id_assoc]
  · change (((Functor.curry.obj simplicialJoinBifunctor).map i).app Δ[0]) ≫ sq.lift = a
    rw [← P.inr_ι, Category.assoc, sq.fac_left, P.isPushout.inr_desc]

private abbrev unstraighteningCone (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} (p : X ⟶ S) (F : SimplicialPresheafDiagram B) :=
  coherentUnstraighteningJoinEquiv p (φ ≫ inclusion F.presheaf) (apex F.presheaf)

set_option backward.isDefEq.respectTransparency false in
private theorem unstraighteningCone_pre (φ : coherentRealization.obj S ⟶ B)
    {X Y : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} (i : X ⟶ Y) (hi : i ≫ q = p)
    (F : SimplicialPresheafDiagram B) (m : Over.mk q ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    (unstraighteningCone φ p F ((Over.homMk i hi : Over.mk p ⟶ Over.mk q) ≫ m)).val =
      simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ (unstraighteningCone φ q F m).val := by
  let t := coherentUnstraighteningNervePoint (D := asSCat F.presheaf) (apex F.presheaf)
  let b := (coherentRealizationAdjunction.homEquiv S _) (φ ≫ inclusion F.presheaf)
  let π := pullback.fst (simplicialOvercategoryProjection t) b
  exact (congrArg (fun z ↦ (simplicialOvercategoryHomEquiv t X z).val) (Category.assoc i m.left π)).trans
    (simplicialOvercategoryHomEquiv_naturality t i (m.left ≫ π))

set_option backward.isDefEq.respectTransparency false in
private theorem unstraighteningCone_post (φ : coherentRealization.obj S ⟶ B)
    {X : SSet.{u}} (p : X ⟶ S) {F G : SimplicialPresheafDiagram B}
    (a : F ⟶ G) (m : Over.mk p ⟶ (coherentUnstraighteningFunctor φ).obj F) :
    (unstraighteningCone φ p G (m ≫ (coherentUnstraighteningFunctor φ).map a)).val =
      (unstraighteningCone φ p F m).val ≫ simplicialNerveFunctor.map (map a) := by
  let eF := coherentUnstraighteningHomEquiv p φ (inclusion F.presheaf) (apex F.presheaf)
  let eG := coherentUnstraighteningHomEquiv p φ (inclusion G.presheaf) (apex G.presheaf)
  let g := eF m
  let n := m ≫ (coherentUnstraighteningFunctor φ).map a
  let ga : coherentStraighteningMarkedMaps p φ G.presheaf :=
    ⟨g.val ≫ map a, by
      rw [← Category.assoc, g.property.1, inclusion_map],
      (congrArg (map a).obj g.property.2).trans (map_apex _)⟩
  have hga : eG n = ga := by
    apply (coherentStraighteningMarkedEquiv p φ G.presheaf).injective
    have hn := coherentStraighteningHomEquiv_naturality_diagram φ (Over.mk p) m a
    have hn' : coherentStraighteningHomEquiv φ (Over.mk p) G n =
        coherentStraighteningHomEquiv φ (Over.mk p) F m ≫ a := hn
    apply SimplicialPresheaf.Transformation.ext_mapValue
    intro x
    change SimplicialPresheafDiagram.component (coherentStraighteningHomEquiv φ (Over.mk p) G n) x = _
    rw [hn', SimplicialPresheafDiagram.component_comp, coherentStraighteningHomEquiv_mk_component,
      show (coherentStraighteningMarkedEquiv p φ G.presheaf) ga =
        coherentStraighteningMarkedToTransformation p φ G.presheaf ga from rfl,
      markedToTransformation_value]
    exact homMap_comp (F := g.val) (G := map a) (H := ga.val) rfl
      (congrArg (fun f : B ⟶ asSCat F.presheaf ↦ f.obj x) g.property.1)
      g.property.2 rfl rfl (markedMap_old_obj p φ G.presheaf ga x) ga.property.2
  let leg := pushout.inl (coherentRealization.map (simplicialJoinInl X (Δ[0] : SSet.{u})))
    (coherentRealization.map p ≫ φ)
  have key : (coherentRealizationAdjunction.homEquiv _ _).symm (unstraighteningCone φ p G n).val =
      (coherentRealizationAdjunction.homEquiv _ _).symm (unstraighteningCone φ p F m).val ≫ map a := by
    calc
      _ = leg ≫ (eG n).val :=
        (coherentUnstraighteningHomEquiv_coneLeg p φ (inclusion G.presheaf) (apex G.presheaf) n).symm
      _ = (leg ≫ g.val) ≫ map a :=
        (congrArg (fun k : coherentStraighteningMarkedMaps p φ G.presheaf ↦ leg ≫ k.val) hga).trans
          (Category.assoc _ _ _).symm
      _ = _ := congrArg (· ≫ map a)
        (coherentUnstraighteningHomEquiv_coneLeg p φ (inclusion F.presheaf) (apex F.presheaf) m)
  apply (coherentRealizationAdjunction.homEquiv _ _).symm.injective
  rw [coherentRealizationAdjunction.homEquiv_naturality_right_symm]
  exact key

set_option backward.isDefEq.respectTransparency false in
private theorem unstraightening_lift (φ : coherentRealization.obj S ⟶ B)
    {F G : SimplicialPresheafDiagram B} (a : F ⟶ G)
    (ha : ∀ x, (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a x))
    {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i] (p : Y ⟶ S) :
    HasLiftingProperty (Over.homMk i rfl : Over.mk (i ≫ p) ⟶ Over.mk p)
      ((coherentUnstraighteningFunctor φ).map a) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let ef := unstraighteningCone φ (i ≫ p) F
  let eg := unstraighteningCone φ p G
  let el := unstraighteningCone φ p F
  let q := simplicialNerveFunctor.map (map a)
  let c := p ≫ (coherentRealizationAdjunction.homEquiv _ _) (φ ≫ inclusion F.presheaf)
  obtain ⟨l, hbase, hleft, hright⟩ := join_exists_lift i q (correspondence_rlp a ha)
    (ef f).val (eg g).val c
    ((ef f).property.1.trans (Category.assoc _ _ _))
    (by
      rw [(eg g).property.1]
      dsimp only [c, q]
      rw [Category.assoc, ← coherentRealizationAdjunction.homEquiv_naturality_right,
        Category.assoc, inclusion_map])
    (by
      rw [← unstraighteningCone_post, ← unstraighteningCone_pre φ i rfl]
      exact congrArg (fun k ↦ (unstraighteningCone φ (i ≫ p) G k).val) sq.w)
  have hapex : simplicialJoinInr Y (Δ[0] : SSet.{u}) ≫ l =
      coherentUnstraighteningNervePoint (D := asSCat F.presheaf) (apex F.presheaf) := by
    rw [← Category.id_comp (simplicialJoinInr Y Δ[0]), ← simplicialJoinInr_naturality i (𝟙 _),
      Category.assoc, hleft]
    exact (ef f).property.2
  let m := el.symm ⟨l, hbase, hapex⟩
  have hm : (el m).val = l := congrArg Subtype.val (el.apply_symm_apply _)
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply ef.injective
    apply Subtype.ext
    rw [unstraighteningCone_pre φ i rfl]
    change simplicialJoinBifunctor.map (i ×ₘ 𝟙 Δ[0]) ≫ (el m).val = _
    rw [hm, hleft]
  · apply eg.injective
    apply Subtype.ext
    rw [unstraighteningCone_post]
    change (el m).val ≫ q = _
    rw [hm, hright]


public section

namespace MarkedSimplicialPresheafDiagram

/-- The projective trivial fibrations are the maps whose marked components are
Cartesian trivial fibrations, tested by right lifting against marked cofibrations. -/
@[expose] def projectiveTrivialFibrations (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  fun _ _ a ↦ ∀ x : B, MarkedSSet.cofibrations.rlp (component a x)

/-- The projective cofibrations of enriched marked diagrams are the maps
with left lifting against the objectwise Cartesian trivial fibrations. -/
@[expose] def projectiveCofibrations (B : SmallSimplicialCategory.{u}) :
    MorphismProperty (MarkedSimplicialPresheafDiagram B) :=
  (projectiveTrivialFibrations B).llp

instance (B : SmallSimplicialCategory.{u}) :
    IsWeaklySaturated.{u} (projectiveCofibrations B) :=
  isWeaklySaturated_llp (projectiveTrivialFibrations B)

end MarkedSimplicialPresheafDiagram

end

open MarkedSimplicialPresheafDiagram (projectiveTrivialFibrations projectiveCofibrations)

private theorem marked_rlp_generators_iff {M N : MarkedSSet.{u}} (a : M ⟶ N) :
    MarkedSSet.cofibrations.rlp a ↔
      (∀ n, HasLiftingProperty (SSet.boundary n).ι a.hom) ∧
      (∀ e : (Δ[1] : SSet.{u}) ⟶ M.obj, e ≫ a.hom ∈ N.marked → e ∈ M.marked) := by
  rw [← MarkedSSet.weakSaturation_cofibrationGenerators, rlp_weakSaturation]
  constructor
  · intro ha
    refine ⟨fun n ↦ (MarkedSSet.hasLiftingProperty_flat_map_iff a _).1
      (ha _ (Or.inl (.mk n))), ?_⟩
    intro e he
    have h := (MarkedSSet.hasLiftingProperty_flatToSharp_iff a Δ[1]).1 (ha _ (Or.inr .mk))
    simpa only [Category.id_comp] using h e (fun k ↦
      (MarkedSSet.sharpEdge (e ≫ a.hom) he).map_mem (MarkedSSet.mem_sharp_marked _ k)) (𝟙 _)
  · rintro ⟨hboundary, hreflect⟩ _ _ i (h | h)
    · cases h with
      | mk n => exact (MarkedSSet.hasLiftingProperty_flat_map_iff a _).2 (hboundary n)
    · cases h
      exact (MarkedSSet.hasLiftingProperty_flatToSharp_iff a Δ[1]).2
        (fun f hf k ↦ hreflect (k ≫ f) (by rw [Category.assoc]; exact hf k))

namespace MarkedSimplicialPresheafDiagram

public section

/-- The objectwise Cartesian trivial fibration condition on the original diagram components
is precisely trivial Kan lifting together with reflection of the specified marks. -/
theorem projectiveTrivialFibrations_iff {F G : MarkedSimplicialPresheafDiagram B}
    (a : F ⟶ G) :
    projectiveTrivialFibrations B a ↔ ∀ x : B,
      (monomorphisms SSet.{u}).rlp (SimplicialPresheafDiagram.component a.hom x) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ F.diagram.presheaf.value x,
        e ≫ SimplicialPresheafDiagram.component a.hom x ∈ G.marked x → e ∈ F.marked x := by
  have test {X Y : SSet.{u}} (p : X ⟶ Y) :
      (monomorphisms SSet.{u}).rlp p ↔ ∀ n, HasLiftingProperty (SSet.boundary n).ι p := by
    rw [SSet.rlp_monomorphisms]
    exact ⟨fun h n ↦ h _ ⟨n⟩, by rintro h _ _ _ ⟨n⟩; exact h n⟩
  exact forall_congr' fun x ↦ (marked_rlp_generators_iff (component a x)).trans
    (and_congr_left' (test _).symm)

end

end MarkedSimplicialPresheafDiagram

set_option backward.isDefEq.respectTransparency false in
private theorem markedUnstraightening_rlp (φ : coherentRealization.obj S ⟶ B)
    {F G : MarkedSimplicialPresheafDiagram B} (a : F ⟶ G) (ha : projectiveTrivialFibrations B a) :
    MarkedSSet.cofibrations.rlp ((coherentMarkedUnstraighteningFunctor φ).map a).left := by
  have h := (MarkedSimplicialPresheafDiagram.projectiveTrivialFibrations_iff a).1 ha
  apply (marked_rlp_generators_iff _).2
  constructor
  · intro n
    change HasLiftingProperty (SSet.boundary n).ι ((coherentUnstraighteningFunctor φ).map a.hom).left
    exact hasLiftingProperty_left_of_forall_over _ _ fun p ↦
      unstraightening_lift φ a.hom (fun x ↦ (h x).1) _ p
  · intro e he
    let m := (coherentUnstraighteningFunctor φ).map a.hom
    apply (mem_coherentMarkedUnstraightening_iff φ F e).2
    unfold coherentUnstraighteningJoinedEdge
    apply (h _).2
    change (straighteningJoinedEdge _ φ e ≫
      SimplicialPresheafDiagram.component ((coherentStraighteningAdjunction φ).counit.app F.diagram) _) ≫
        SimplicialPresheafDiagram.component a.hom _ ∈ _
    rw [Category.assoc, ← SimplicialPresheafDiagram.component_comp]
    have hn := (coherentStraighteningAdjunction φ).counit.naturality a.hom
    change (coherentStraighteningFunctor φ).map m ≫
      (coherentStraighteningAdjunction φ).counit.app G.diagram =
        (coherentStraighteningAdjunction φ).counit.app F.diagram ≫ a.hom at hn
    rw [← hn]
    exact (joinedEdge_comp_mem_iff φ G m ((coherentStraighteningAdjunction φ).counit.app G.diagram) e).2
      ((mem_coherentMarkedUnstraightening_iff φ G _).1 he)

public section

/-- HTT Proposition 3.2.1.7. The actual marked coherent straightening sends every
Cartesian cofibration over any simplicial set to a projective cofibration. -/
theorem coherentMarkedStraightening_map_projectiveCofibration
    (φ : coherentRealization.obj S ⟶ B) {X Y : MarkedSSetOver S} (i : X ⟶ Y)
    (hi : MarkedSSet.cofibrationsOver S i) :
    projectiveCofibrations B ((coherentMarkedStraighteningFunctor φ).map i) := by
  intro F G a ha
  apply ((coherentMarkedStraighteningAdjunction φ).hasLiftingProperty_iff i a).2
  let := markedUnstraightening_rlp φ a ha i.left hi
  exact HasLiftingProperty.over i _

end

end

end HigherToposTheory
