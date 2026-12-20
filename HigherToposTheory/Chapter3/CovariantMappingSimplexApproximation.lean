module

public import HigherToposTheory.Chapter2.CocartesianEdges
public import HigherToposTheory.Chapter3.MarkedFinalFiberExtension
public import HigherToposTheory.Chapter3.MarkedMappingSimplexGluing
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalence

import HigherToposTheory.Chapter3.MarkedPushoutProducts
import all HigherToposTheory.Chapter3.MarkedOppositeFamily
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.CovariantMappingSimplexQuasiEquivalenceRestriction
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import Mathlib.CategoryTheory.ComposableArrows.Basic

/-!
# Marked covariant mapping-simplex approximations

The coCartesian dual of [HTT Proposition 3.2.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=202),
April 2017, printed pp. 184–185. Factor the given family at the initial
vertex, extend along the opposite of a marked anodyne map, and then attach
the inductively constructed tail along the first coface.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSSet

noncomputable section

private theorem opEdgeMap_unopEdge {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X.op) :
    LeanFormalizations.Quasicategories.opEdgeMap (unopEdge e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [LeanFormalizations.Quasicategories.opEdgeMap,
    LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap, yonedaEquiv_unopEdge,
    Equiv.symm_apply_apply]

/-- Mark exactly the coCartesian edges of the given map. -/
@[expose]
def naturalCocartesian {X S : SSet.{u}} (p : X ⟶ S) (hp : IsCocartesianFibration p) :
    MarkedSSet.{u} where
  obj := X
  marked := {e | HigherToposTheory.IsCocartesianEdge p e}
  const_mem x := by
    change IsCartesianEdge (SSet.opFunctor.map p)
      (LeanFormalizations.Quasicategories.opEdgeMap (SSet.const x))
    have e : LeanFormalizations.Quasicategories.opEdgeMap (SSet.const x) =
        (SSet.const (SSet.opObjEquiv.symm x) : (Δ[1] : SSet.{u}) ⟶ X.op) := by
      rw [← opEdgeMap_unopEdge (SSet.const (SSet.opObjEquiv.symm x) :
        (Δ[1] : SSet.{u}) ⟶ X.op), unopEdge_const, Equiv.apply_symm_apply]
    rw [e]
    exact hp.isCartesianEdge_const _

/-- Project the naturally coCartesian-marked total space to the sharp base. -/
@[expose]
def naturalCocartesianHom {X S : SSet.{u}} (p : X ⟶ S) (hp : IsCocartesianFibration p) :
    naturalCocartesian p hp ⟶ sharp.obj S := ⟨p, fun _ ↦ trivial⟩

set_option backward.isDefEq.respectTransparency false in
private def naturalCocartesianOppositeIso {X S : SSet.{u}} (p : X ⟶ S)
    (hp : IsCocartesianFibration p) :
    oppositeFunctor.obj (naturalCocartesian p hp) ≅ natural (SSet.opFunctor.map p) hp where
  hom := ⟨𝟙 _, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{u}) ⟶ X.op := e
    have h : IsCartesianEdge (SSet.opFunctor.map p)
        (LeanFormalizations.Quasicategories.opEdgeMap (unopEdge e')) := he
    change IsCartesianEdge (SSet.opFunctor.map p) (e' ≫ 𝟙 X.op)
    simpa only [Category.comp_id, opEdgeMap_unopEdge] using h⟩
  inv := ⟨𝟙 _, fun {e} he ↦ by
    let e' : (Δ[1] : SSet.{u}) ⟶ X.op := e
    have h : IsCartesianEdge (SSet.opFunctor.map p) e' := he
    change IsCartesianEdge (SSet.opFunctor.map p)
      (LeanFormalizations.Quasicategories.opEdgeMap (unopEdge (e' ≫ 𝟙 X.op)))
    simpa only [Category.comp_id, opEdgeMap_unopEdge] using h⟩
  hom_inv_id := hom_ext (Category.id_comp (𝟙 X.op))
  inv_hom_id := hom_ext (Category.id_comp (𝟙 X.op))

/-- The initial vertex of a fully marked simplex, as the represented simplex operator. -/
abbrev markedInitialVertex (n : ℕ) : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj Δ[n] :=
  (flatHomEquiv _ _).symm (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))

private theorem markedFinalVertex_hom_eq (n : ℕ) :
    (markedFinalVertex.{u} n).hom =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (Fin.last n)) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro k
  fin_cases k
  rfl

private theorem markedAnodyne_opposite_markedInitialVertex (n : ℕ) :
    markedAnodyne (oppositeFunctor.map (markedInitialVertex.{u} n)) := by
  let e₀ := flatOppositeIso (Δ[0] : SSet.{u}) ≪≫ flat.mapIso (stdSimplex.opIso ⦋0⦌)
  let e := sharpSimplexOppositeIso.{u} ⦋n⦌
  have w : oppositeFunctor.map (markedInitialVertex.{u} n) ≫ e.hom =
      e₀.hom ≫ markedFinalVertex.{u} n := by
    apply hom_ext
    change SSet.opFunctor.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)) ≫ e.hom.hom =
      (𝟙 _ ≫ (stdSimplex.opIso ⦋0⦌).hom) ≫ (markedFinalVertex n).hom
    rw [Category.id_comp, markedFinalVertex_hom_eq]
    simp only [e, sharpSimplexOppositeIso_hom_hom]
    rw [simplexOpIso_hom_naturality, rev_map_simplexVertex, Fin.rev_zero]
  exact (markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk e₀ e w.symm)).2
    (markedAnodyne_markedFinalVertex n)

/-- A coCartesian fibration lifts marked maps whose opposites are marked anodyne. -/
private theorem hasLiftingProperty_naturalCocartesianHom_of_markedAnodyne_opposite
    {X S : SSet.{u}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    {A B : MarkedSSet.{u}} (f : A ⟶ B) (hf : markedAnodyne (oppositeFunctor.map f)) :
    HasLiftingProperty f (naturalCocartesianHom p hp) := by
  let F := oppositeFunctor.{u}
  let q := naturalCocartesianHom p hp
  let ap := naturalCocartesianOppositeIso p hp
  let ab := sharpOppositeIso S
  have wb : F.map q ≫ ab.hom = ap.hom ≫ naturalHom (SSet.opFunctor.map p) hp := by
    apply hom_ext
    change SSet.opFunctor.map p ≫ 𝟙 _ = 𝟙 _ ≫ SSet.opFunctor.map p
    rw [Category.comp_id, Category.id_comp]
  have L : HasLiftingProperty (F.map f) (F.map q) :=
    (HasLiftingProperty.iff_of_arrow_iso_right _ (Arrow.isoMk ap ab wb.symm)).2
      (rlp_markedAnodyne_naturalHom hp _ hf)
  have L' := (hasLiftingProperty_oppositeFunctor_map_iff f (F.map q)).1 L
  have wq : F.map (F.map q) ≫ (opOpIso _).hom = (opOpIso _).hom ≫ q :=
    oppositeFunctorCompIso.hom.naturality q
  exact (HasLiftingProperty.iff_of_arrow_iso_right _
    (Arrow.isoMk (opOpIso _) (opOpIso _) wq.symm)).1 L'

set_option backward.isDefEq.respectTransparency false in
/-- A diagram over the first endpoint of a base cylinder extends to a
cylinder whose time-direction edges are coCartesian. -/
theorem exists_cocartesian_lift_leftCylinder {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (a : K ⟶ X)
    (b : (Δ[1] : SSet.{u}) ⊗ K ⟶ S)
    (w : a ≫ p = lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2))
      (𝟙 K) ≫ b) :
    ∃ c : (Δ[1] : SSet.{u}) ⊗ K ⟶ X,
      lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 K) ≫ c = a ∧
      c ≫ p = b ∧ ∀ x : K _⦋0⦌,
        IsCocartesianEdge p (lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const x) ≫ c) := by
  let A := flat.obj (Δ[0] : SSet.{u})
  let B := sharp.obj (Δ[1] : SSet.{u})
  let Z := flat.obj K
  let v : A ⟶ B := markedInitialVertex 1
  let j := v ▷ Z
  let F := oppositeFunctor.{u}
  let : F.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let eA := CartesianMonoidalCategory.prodComparisonIso F A Z
  let eB := CartesianMonoidalCategory.prodComparisonIso F B Z
  have hj : markedAnodyne (F.map j) := by
    refine (markedAnodyne.arrow_mk_iso_iff (Arrow.isoMk eA eB ?_)).2
      (markedAnodyne_whiskerRight (markedAnodyne_opposite_markedInitialVertex 1) (F.obj Z))
    change F.map (v ▷ Z) ≫ eB.hom = eA.hom ≫ (F.map v ▷ F.obj Z)
    have hn := CartesianMonoidalCategory.prodComparison_natural F v (𝟙 Z)
    rw [F.map_id Z, tensorHom_id, tensorHom_id] at hn
    exact hn
  let A' := naturalCocartesian p hp
  let top : A ⊗ Z ⟶ A' := snd A Z ≫ (flatHomEquiv K A').symm a
  let base : B ⊗ Z ⟶ sharp.obj S := (sharpHomEquiv _ _).symm b
  let i : K ⟶ (Δ[0] : SSet.{u}) ⊗ K :=
    lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K)
  have hi : i ≫ j.hom =
      lift (stdSimplex.isTerminalObj₀.from K ≫ stdSimplex.δ (1 : Fin 2)) (𝟙 K) := by
    change i ≫ (v.hom ▷ K) = _
    rw [lift_whiskerRight]
    rfl
  have htop : top.hom = snd (Δ[0] : SSet.{u}) K ≫ a := rfl
  have sq : CommSq top j (naturalCocartesianHom p hp) base := by
    apply CommSq.mk
    apply hom_ext
    change top.hom ≫ p = j.hom ≫ b
    have hi' : snd (Δ[0] : SSet.{u}) K ≫ i = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp [i]
    calc top.hom ≫ p = snd (Δ[0] : SSet.{u}) K ≫ (a ≫ p) := by
          exact congrArg (· ≫ p) htop |>.trans (Category.assoc _ _ _)
      _ = snd (Δ[0] : SSet.{u}) K ≫ (i ≫ j.hom) ≫ b := by rw [hi, w]
      _ = j.hom ≫ b := by
        rw [show j.hom = (v.hom ▷ K) from rfl]
        simp only [← Category.assoc, hi', Category.id_comp]
  obtain ⟨l⟩ :=
    ((hasLiftingProperty_naturalCocartesianHom_of_markedAnodyne_opposite hp j hj).sq_hasLift
      sq).exists_lift
  refine ⟨l.l.hom, ?_, congrArg MarkedSSet.Hom.hom l.fac_right, ?_⟩
  · rw [← hi, Category.assoc, show j.hom ≫ l.l.hom = top.hom from
      congrArg MarkedSSet.Hom.hom l.fac_left, htop, lift_snd_assoc, Category.id_comp]
  · intro x
    exact l.l.map_mem ((mem_tensorObj_marked_iff B Z _).2
      ⟨trivial, ⟨x, (lift_snd _ _).symm⟩⟩)

private def oppositePushoutProduct {A B X Y : MarkedSSet.{u}} {i : A ⟶ B} {j : X ⟶ Y}
    (P : (curriedTensor MarkedSSet.{u}).PushoutObjObj i j) :
    (curriedTensor MarkedSSet.{u}).PushoutObjObj (oppositeFunctor.map i) (oppositeFunctor.map j) := by
  let F := oppositeFunctor.{u}
  let : F.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let e (V W : MarkedSSet.{u}) := CartesianMonoidalCategory.prodComparisonIso F V W
  have hL (V : MarkedSSet.{u}) {W Z : MarkedSSet.{u}} (g : W ⟶ Z) :
      F.map (V ◁ g) ≫ (e V Z).hom = (e V W).hom ≫ (F.obj V ◁ F.map g) := by
    simpa [e, id_tensorHom] using CartesianMonoidalCategory.prodComparison_natural F (𝟙 V) g
  have hR {V W : MarkedSSet.{u}} (g : V ⟶ W) (Z : MarkedSSet.{u}) :
      F.map (g ▷ Z) ≫ (e W Z).hom = (e V Z).hom ≫ (F.map g ▷ F.obj Z) := by
    simpa [e, tensorHom_id] using CartesianMonoidalCategory.prodComparison_natural F g (𝟙 Z)
  exact
    { pt := F.obj P.pt
      inl := (e B X).inv ≫ F.map P.inl
      inr := (e A Y).inv ≫ F.map P.inr
      isPushout := by
        refine (P.isPushout.map F).of_iso' (e A X).symm (e B X).symm (e A Y).symm
          (Iso.refl _) ?_ ?_ (by simp) (by simp)
        · change (e A X).inv ≫ F.map (i ▷ X) = (F.map i ▷ F.obj X) ≫ (e B X).inv
          apply (cancel_mono (e B X).hom).1
          simp only [Category.assoc, hR, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
        · change (e A X).inv ≫ F.map (A ◁ j) = (F.obj A ◁ F.map j) ≫ (e A Y).inv
          apply (cancel_mono (e A Y).hom).1
          simp only [Category.assoc, hL, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
      ι := F.map P.ι ≫ (e B Y).hom
      inl_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inl_ι]
        change (e B X).inv ≫ F.map (B ◁ j) ≫ (e B Y).hom = F.obj B ◁ F.map j
        rw [hL, Iso.inv_hom_id_assoc]
      inr_ι := by
        rw [Category.assoc, ← F.map_comp_assoc, P.inr_ι]
        change (e A Y).inv ≫ F.map (i ▷ Y) ≫ (e B Y).hom = F.map i ▷ F.obj Y
        rw [hR, Iso.inv_hom_id_assoc] }

private theorem hasLiftingProperty_initialVertexProduct {X : SSet.{u}} {n : ℕ}
    {p : X ⟶ Δ[n]} (hp : IsCocartesianFibration p) {A B : SSet.{u}} (i : A ⟶ B) [Mono i] :
    HasLiftingProperty
      (Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map i)
        (markedInitialVertex n)).ι (naturalCocartesianHom p hp) := by
  let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor MarkedSSet.{u}) (flat.map i)
    (markedInitialVertex n)
  let Q := oppositePushoutProduct P
  let F := oppositeFunctor.{u}
  let : F.IsEquivalence := oppositeEquivalence.isEquivalence_functor
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hp' : cofibrations (F.map (flat.map i)) := (cofibrations_iff _).2
    (show Mono (SSet.opFunctor.map i) by infer_instance)
  have hQ : markedAnodyne Q.ι :=
    (markedAnodyne_pushoutProduct_iff Q).1 <| (markedAnodyne_pushoutProduct_comm).1
      (markedAnodyne_pushoutProduct (markedAnodyne_opposite_markedInitialVertex n) hp')
  let e := CartesianMonoidalCategory.prodComparisonIso F (flat.obj B) (sharp.obj (Δ[n] : SSet.{u}))
  have hmap : markedAnodyne (F.map P.ι) := by
    have h : markedAnodyne (Q.ι ≫ e.inv) :=
      markedAnodyne.comp_mem _ _ hQ (markedAnodyne.of_isIso e.inv)
    change markedAnodyne ((F.map P.ι ≫ e.hom) ≫ e.inv) at h
    simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  exact hasLiftingProperty_naturalCocartesianHom_of_markedAnodyne_opposite hp P.ι hmap

/-- The initial-fiber factorization and extension of a marked coCartesian
family. The evaluation map uses the actual chosen pullback. -/
theorem exists_markedFamilyExtension_initialFiber {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCocartesianFibration p)
    (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _) :
    ∃ (F : MapFactorizationData (monomorphisms SSet.{u}) trivialKanFibrations
        (markedFamilyVertexMap (naturalCocartesianHom p hp) (markedInitialVertex n) s hs))
      (s' : flat.obj F.Z ⊗ sharp.obj Δ[n] ⟶ naturalCocartesian p hp)
      (hs' : s' ≫ naturalCocartesianHom p hp = snd _ _),
      (flat.map F.i ▷ sharp.obj Δ[n]) ≫ s' = s ∧
        markedFamilyVertexMap (naturalCocartesianHom p hp) (markedInitialVertex n) s' hs' = F.p :=
  exists_markedFamilyExtension_atVertex _ _ (fun i ↦ hasLiftingProperty_initialVertexProduct hp i) s hs

open LeanFormalizations.Quasicategories
  (covariantMappingSimplex covariantMappingSimplexProjection covariantMappingSimplexMap
    covariantMappingSimplexZeroIso covariantMappingSimplexZeroIso_inv_app
    covariantMappingSimplexVertexFiberIso covariantMappingSimplexVertexFiberIso_inv_fst covariantMappingSimplexFiberComparison
    covariantMappingSimplexFiberComparison_fst covariantMappingSimplexInitialProductMap
    covariantMappingSimplexInitialProductMap_app covariantMappingSimplexInitialProductMap_projection
    covariantMappingSimplexMarkedEdges covariantMappingSimplexMarkedEdges_yonedaEquiv_symm
    isPullback_covariantMappingSimplexMap IsCovariantMappingSimplexQuasiEquivalence)

/-- The projection of the marked covariant mapping simplex to the sharp simplex. -/
@[expose]
def markedCovariantMappingSimplexProjection {n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u}) :
    markedCovariantMappingSimplex D ⟶ sharp.obj Δ[n] :=
  ⟨covariantMappingSimplexProjection D, fun _ ↦ trivial⟩

@[reassoc (attr := simp)]
private theorem markedInitialProduct_projection {n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u}) :
    markedCovariantMappingSimplexInitialProductMap D ≫ markedCovariantMappingSimplexProjection D =
      snd _ _ := hom_ext (covariantMappingSimplexInitialProductMap_projection D)

@[reassoc]
private theorem markedMap_projection {m n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u}) (g : ⦋m⦌ ⟶ ⦋n⦌) :
    markedCovariantMappingSimplexMap D g ≫ markedCovariantMappingSimplexProjection D =
      markedCovariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ D) ≫
        sharp.map (stdSimplex.map g) :=
  hom_ext (isPullback_covariantMappingSimplexMap D g).w

private theorem zeroIso_hom_app (D : Fin 1 ⥤ SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (a : (D.obj 0).obj d) :
    (covariantMappingSimplexZeroIso D).hom.app d ⟨SimplexCategory.const d.unop ⦋0⦌ 0, a⟩ = a := by
  rw [← covariantMappingSimplexZeroIso_inv_app]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (covariantMappingSimplexZeroIso D).inv_hom_id d) a

private def markedZeroProjection (D : Fin 1 ⥤ SSet.{u}) : markedCovariantMappingSimplex D ⟶ flat.obj (D.obj 0) where
  hom := (covariantMappingSimplexZeroIso D).hom
  map_mem {e} h := by
    change e ∈ covariantMappingSimplexMarkedEdges D at h
    change (e ≫ (covariantMappingSimplexZeroIso D).hom) ∈ (flat.obj (D.obj 0)).marked
    let e' : (Δ[1] : SSet.{u}) ⟶ covariantMappingSimplex D := e
    have he : IsDegenerateEdge (e' ≫ (covariantMappingSimplexZeroIso D).hom) := by
      apply (isDegenerateEdge_iff_mem_degenerate _).2
      have hm : e' ∈ covariantMappingSimplexMarkedEdges D := h
      obtain ⟨⟨v, a⟩, hv'⟩ := SSet.yonedaEquiv.symm.surjective e'
      rw [← hv'] at hm ⊢
      have hv := SimplexCategory.eq_const_to_zero v
      subst v
      let y : (covariantMappingSimplex D) _⦋1⦌ := ⟨SimplexCategory.const ⦋1⦌ ⦋0⦌ 0, a⟩
      change SSet.yonedaEquiv (SSet.yonedaEquiv.symm y ≫ (covariantMappingSimplexZeroIso D).hom) ∈ _
      rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
      have he := zeroIso_hom_app D (Opposite.op ⦋1⦌) a
      exact he.symm ▸ (covariantMappingSimplexMarkedEdges_yonedaEquiv_symm D _ _).1 hm
    obtain ⟨x, hx⟩ := he
    exact (mem_flat_marked_iff _ _).2 ⟨x, hx.symm⟩

private def markedZeroFamily (D : Fin 1 ⥤ SSet.{u}) :
    markedCovariantMappingSimplex D ⟶ flat.obj (D.obj 0) ⊗ sharp.obj Δ[0] :=
  lift (markedZeroProjection D) (markedCovariantMappingSimplexProjection D)

private theorem initialProduct_at_const_zero {n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u})
    (d : SimplexCategoryᵒᵖ) (a : (D.obj 0).obj d) :
    (covariantMappingSimplexInitialProductMap D).app d
      (a, SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋n⦌ 0)) =
      (⟨SimplexCategory.const d.unop ⦋n⦌ 0, a⟩ : (covariantMappingSimplex D).obj d) := by
  rw [covariantMappingSimplexInitialProductMap_app]
  have he : (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) = 𝟙 (0 : Fin (n + 1)) := Subsingleton.elim _ _
  have h : D.map (homOfLE (Fin.zero_le (0 : Fin (n + 1)))) = 𝟙 (D.obj 0) :=
    (congrArg D.map he).trans (D.map_id _)
  exact congrArg (Sigma.mk (SimplexCategory.const d.unop ⦋n⦌ (0 : Fin (n + 1))))
    (congrArg (fun g : D.obj 0 ⟶ D.obj 0 ↦ g.app d a) h)

private theorem markedInitialProduct_zeroFamily (D : Fin 1 ⥤ SSet.{u}) :
    markedCovariantMappingSimplexInitialProductMap D ≫ markedZeroFamily D = 𝟙 _ := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, markedZeroFamily, lift_fst, Category.id_comp]
    apply hom_ext
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, v⟩
    let a' : (D.obj 0).obj d := a
    let v' : (Δ[0] : SSet.{u}).obj d := v
    change (covariantMappingSimplexZeroIso D).hom.app d
      ((covariantMappingSimplexInitialProductMap D).app d (a', v')) = a'
    have h : v' = stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0) :=
      stdSimplex.objEquiv.injective ((SimplexCategory.eq_const_to_zero _).trans
        (Equiv.apply_symm_apply _ _).symm)
    rw [h, initialProduct_at_const_zero, zeroIso_hom_app]
  · rw [Category.assoc, markedZeroFamily, lift_snd, Category.id_comp, markedInitialProduct_projection]

private theorem initialProduct_atVertex_hom {n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u}) :
    (atMarkedVertex (D.obj 0) (markedInitialVertex n)).hom ≫
      covariantMappingSimplexInitialProductMap D =
      (covariantMappingSimplexVertexFiberIso D 0).inv ≫ pullback.fst _ _ := by
  rw [covariantMappingSimplexVertexFiberIso_inv_fst]
  let g := SimplexCategory.const ⦋0⦌ ⦋n⦌ (0 : Fin (n + 1))
  let a₀ : D.obj 0 ⟶ (D.obj 0) ⊗ (Δ[n] : SSet.{u}) :=
    (atMarkedVertex (D.obj 0) (markedInitialVertex n)).hom
  have ha : a₀ = lift (𝟙 (D.obj 0)) (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.map g) := by
    apply CartesianMonoidalCategory.hom_ext
    · exact (congrArg Hom.hom (atMarkedVertex_fst _ (markedInitialVertex n))).trans
        (lift_fst _ _).symm
    · exact (congrArg Hom.hom (atMarkedVertex_snd _ (markedInitialVertex n))).trans
        (lift_snd _ _).symm
  change a₀ ≫ covariantMappingSimplexInitialProductMap D = _
  rw [ha]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro a
  let d0 := SimplexCategory.const d.unop ⦋0⦌ (0 : Fin 1)
  change (covariantMappingSimplexInitialProductMap D).app d
      (a, (stdSimplex.map g).app d ((stdSimplex.isTerminalObj₀.from (D.obj 0)).app d a)) =
    (covariantMappingSimplexMap D g).app d
      ((covariantMappingSimplexZeroIso (g.toOrderHom.toFunctor ⋙ D)).inv.app d a)
  have h : (stdSimplex.isTerminalObj₀.from (D.obj 0)).app d a = stdSimplex.objEquiv.symm d0 :=
    stdSimplex.objEquiv.injective ((SimplexCategory.eq_const_to_zero _).trans
      (Equiv.apply_symm_apply _ _).symm)
  rw [h, ← SSet.stdSimplex.objEquiv_symm_comp d0 g, SimplexCategory.const_comp]
  change (covariantMappingSimplexInitialProductMap D).app d
      (a, stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋n⦌ 0)) = _
  refine (initialProduct_at_const_zero D d a).trans ?_
  let D' := g.toOrderHom.toFunctor ⋙ D
  let a' : (D'.obj 0).obj d := a
  exact (congrArg (fun v : (covariantMappingSimplex D').obj d ↦
    (covariantMappingSimplexMap D g).app d v)
    (covariantMappingSimplexZeroIso_inv_app D' d a')).symm

private theorem comparison_atInitialFiber {n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u}) {X : SSet.{u}}
    {p : X ⟶ Δ[n]} (hp : IsCocartesianFibration p)
    (f : markedCovariantMappingSimplex D ⟶ naturalCocartesian p hp)
    (hbase : f ≫ naturalCocartesianHom p hp = markedCovariantMappingSimplexProjection D)
    (s : flat.obj (D.obj 0) ⊗ sharp.obj Δ[n] ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _)
    (h : markedCovariantMappingSimplexInitialProductMap D ≫ f = s) :
    covariantMappingSimplexFiberComparison D p f.hom (congrArg Hom.hom hbase) 0 =
      markedFamilyVertexMap (naturalCocartesianHom p hp) (markedInitialVertex n) s hs := by
  apply pullback.hom_ext
  · let q : covariantMappingSimplex D ⟶ X := f.hom
    let v := stdSimplex.{u}.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ (0 : Fin (n + 1)))
    let hq : q ≫ p = covariantMappingSimplexProjection D := congrArg Hom.hom hbase
    let a₀ : D.obj 0 ⟶ D.obj 0 ⊗ (Δ[n] : SSet.{u}) :=
      (atMarkedVertex (D.obj 0) (markedInitialVertex n)).hom
    let s₀ : D.obj 0 ⊗ (Δ[n] : SSet.{u}) ⟶ X := s.hom
    have he : (a₀ ≫ covariantMappingSimplexInitialProductMap D) ≫ q = a₀ ≫ s₀ :=
      (Category.assoc _ _ _).trans (congrArg (a₀ ≫ ·) (congrArg Hom.hom h))
    exact (covariantMappingSimplexFiberComparison_fst D p q hq 0).trans
      ((congrArg (· ≫ q) (initialProduct_atVertex_hom D).symm).trans
        (he.trans (markedFamilyVertexMap_fst _ _ s hs).symm))
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem cocartesianPullback {U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S) : IsCocartesianFibration (pullback.snd p b) :=
  (isCocartesianFibration_iff_shared _).2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback
      (IsPullback.of_hasPullback p b) ((isCocartesianFibration_iff_shared _).1 hp))

private theorem cocartesianPullback_edge {U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S) (e : (Δ[1] : SSet.{u}) ⟶ pullback p b) :
    HigherToposTheory.IsCocartesianEdge (pullback.snd p b) e ↔
      HigherToposTheory.IsCocartesianEdge p (e ≫ pullback.fst p b) := by
  let O := SSet.opFunctor.{u}
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  change IsCartesianEdge (O.map (pullback.snd p b)) (LeanFormalizations.Quasicategories.opEdgeMap e) ↔
    IsCartesianEdge (O.map p) (LeanFormalizations.Quasicategories.opEdgeMap (e ≫ pullback.fst p b))
  have eq : LeanFormalizations.Quasicategories.opEdgeMap (e ≫ pullback.fst p b) =
      LeanFormalizations.Quasicategories.opEdgeMap e ≫ O.map (pullback.fst p b) := by
    simp only [LeanFormalizations.Quasicategories.opEdgeMap, Functor.map_comp, Category.assoc, O]
  rw [eq]
  exact IsCartesianFibration.isCartesianEdge_iff_of_isPullback hp
    ((IsPullback.of_hasPullback p b).map O) _

private def markedPullbackFst {U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S) :
    naturalCocartesian (pullback.snd p b) (cocartesianPullback hp b) ⟶ naturalCocartesian p hp where
  hom := pullback.fst p b
  map_mem {e} he := (cocartesianPullback_edge hp b e).1 he

private theorem markedPullbackFst_over {U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S) :
    markedPullbackFst hp b ≫ naturalCocartesianHom p hp =
      naturalCocartesianHom (pullback.snd p b) (cocartesianPullback hp b) ≫ sharp.map b :=
  hom_ext pullback.condition

private def restrictCocartesianFamily {A U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S)
    (s : flat.obj A ⊗ sharp.obj S ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _) :
    flat.obj A ⊗ sharp.obj U ⟶ naturalCocartesian (pullback.snd p b) (cocartesianPullback hp b) := by
  let a := flat.obj A ◁ sharp.map b
  let top : A ⊗ U ⟶ X := (a ≫ s).hom
  have ht : top ≫ p = snd A U ≫ b := by
    let s₀ : A ⊗ S ⟶ X := s.hom
    change ((A ◁ b) ≫ s₀) ≫ p = _
    have h : s₀ ≫ p = snd A S := congrArg Hom.hom hs
    rw [Category.assoc, h, whiskerLeft_snd]
  exact
    { hom := pullback.lift top (snd A U) ht
      map_mem := fun {e} he ↦ by
        apply (cocartesianPullback_edge hp b _).2
        let e' : (Δ[1] : SSet.{u}) ⟶ A ⊗ U := e
        change HigherToposTheory.IsCocartesianEdge p ((e' ≫ pullback.lift top (snd A U) ht) ≫ _)
        rw [Category.assoc, pullback.lift_fst]
        exact (a ≫ s).map_mem he }

@[reassoc (attr := simp)]
private theorem restrictCocartesianFamily_snd {A U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S)
    (s : flat.obj A ⊗ sharp.obj S ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _) :
    restrictCocartesianFamily hp b s hs ≫ naturalCocartesianHom _ (cocartesianPullback hp b) = snd _ _ :=
  hom_ext (pullback.lift_snd _ _ _)

@[reassoc (attr := simp)]
private theorem restrictCocartesianFamily_fst {A U X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (b : U ⟶ S)
    (s : flat.obj A ⊗ sharp.obj S ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _) :
    restrictCocartesianFamily hp b s hs ≫ markedPullbackFst hp b =
      (flat.obj A ◁ sharp.map b) ≫ s :=
  hom_ext (pullback.lift_fst _ _ _)

private theorem categoricalEquivalence_of_trivialKan {A B : SSet.{u}} {f : A ⟶ B}
    (h : trivialKanFibrations f) : categoricalEquivalences f :=
  categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])

private theorem quasiEquivalence_of_fiberwise {n : ℕ} {X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCocartesianFibration p) (D : Fin (n + 1) ⥤ SSet.{u})
    (f : markedCovariantMappingSimplex D ⟶ naturalCocartesian p hp)
    (h : f ≫ naturalCocartesianHom p hp = markedCovariantMappingSimplexProjection D)
    (fibers : ∀ i, categoricalEquivalences
      (covariantMappingSimplexFiberComparison D p f.hom (congrArg Hom.hom h) i)) :
    IsCovariantMappingSimplexQuasiEquivalence D p f.hom :=
  ⟨(isCocartesianFibration_iff_shared _).1 hp, congrArg Hom.hom h,
    fun _ he ↦ (isCocartesianEdge_iff_shared _ _).1 (f.map_mem he), fibers⟩

private theorem fiberComparison_eq_of_commSq {m n : ℕ} (D : Fin (n + 1) ⥤ SSet.{u})
    {X : SSet.{u}} (p : X ⟶ Δ[n]) (g : ⦋m⦌ ⟶ ⦋n⦌)
    (f : covariantMappingSimplex D ⟶ X) (w : f ≫ p = covariantMappingSimplexProjection D)
    (f' : covariantMappingSimplex (g.toOrderHom.toFunctor ⋙ D) ⟶ pullback p (stdSimplex.map g))
    (w' : f' ≫ pullback.snd p (stdSimplex.map g) =
      covariantMappingSimplexProjection (g.toOrderHom.toFunctor ⋙ D))
    (hf : covariantMappingSimplexMap D g ≫ f = f' ≫ pullback.fst p (stdSimplex.map g))
    (i : Fin (m + 1)) :
    covariantMappingSimplexFiberComparison (g.toOrderHom.toFunctor ⋙ D)
      (pullback.snd p (stdSimplex.map g)) f' w' i ≫
        (LeanFormalizations.Quasicategories.covariantMappingSimplexRestrictionVertexFiberIso p g i).hom =
      covariantMappingSimplexFiberComparison D p f w (g.toOrderHom i) := by
  have hf' : LeanFormalizations.Quasicategories.covariantMappingSimplexComparisonRestriction D p f w g = f' := by
    apply pullback.hom_ext
    · rw [LeanFormalizations.Quasicategories.covariantMappingSimplexComparisonRestriction_fst]
      exact hf
    · rw [LeanFormalizations.Quasicategories.covariantMappingSimplexComparisonRestriction_snd]
      exact w'.symm
  have h := LeanFormalizations.Quasicategories.covariantMappingSimplexFiberComparison_restriction D p f w g i
  simpa only [hf'] using h

/-- The coCartesian dual of HTT Proposition 3.2.2.11. The supplied marked
family factors, over the same simplex, through the initial product of the
actual marked covariant mapping simplex. The first parameter map is monic
and the comparison of actual initial fibers is a trivial Kan fibration. -/
theorem exists_covariantMappingSimplexApproximation {n : ℕ} {A X : SSet.{u}} {p : X ⟶ Δ[n]}
    (hp : IsCocartesianFibration p)
    (s : flat.obj A ⊗ sharp.obj Δ[n] ⟶ naturalCocartesian p hp)
    (hs : s ≫ naturalCocartesianHom p hp = snd _ _) :
    ∃ (D : Fin (n + 1) ⥤ SSet.{u}) (a : A ⟶ D.obj 0)
      (f : markedCovariantMappingSimplex D ⟶ naturalCocartesian p hp)
      (hbase : f ≫ naturalCocartesianHom p hp = markedCovariantMappingSimplexProjection D),
      IsCovariantMappingSimplexQuasiEquivalence D p f.hom ∧
        (flat.map a ▷ sharp.obj Δ[n]) ≫ markedCovariantMappingSimplexInitialProductMap D ≫ f = s ∧
        Mono a ∧ trivialKanFibrations
          (covariantMappingSimplexFiberComparison D p f.hom (congrArg Hom.hom hbase) 0) := by
  induction n generalizing A X with
  | zero =>
    obtain ⟨F, s', hs', hExt, hF⟩ := exists_markedFamilyExtension_initialFiber hp s hs
    let D : Fin 1 ⥤ SSet.{u} := (Functor.const _).obj F.Z
    let f := markedZeroFamily D ≫ s'
    have hbase : f ≫ naturalCocartesianHom p hp = markedCovariantMappingSimplexProjection D := by
      change (markedZeroFamily D ≫ s') ≫ naturalCocartesianHom p hp = _
      rw [Category.assoc, hs']
      exact lift_snd _ _
    have hInit : markedCovariantMappingSimplexInitialProductMap D ≫ f = s' := by
      change _ ≫ markedZeroFamily D ≫ s' = s'
      rw [← Category.assoc, markedInitialProduct_zeroFamily]
      exact Category.id_comp _
    have hT : trivialKanFibrations
        (covariantMappingSimplexFiberComparison D p f.hom (congrArg Hom.hom hbase) 0) := by
      rw [comparison_atInitialFiber D hp f hbase s' hs' hInit, hF]
      exact F.hp
    refine ⟨D, F.i, f, hbase, quasiEquivalence_of_fiberwise hp D f hbase ?_,
      ?_, F.hi, hT⟩
    · intro i
      have hi : i = 0 := Fin.eq_zero i
      subst i
      exact categoricalEquivalence_of_trivialKan hT
    · rw [hInit]
      exact hExt
  | succ n ih =>
    obtain ⟨F, s', hs', hExt, hF⟩ := exists_markedFamilyExtension_initialFiber hp s hs
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let b := stdSimplex.{u}.map δ
    let t := pullback.snd p b
    let ht : IsCocartesianFibration t := cocartesianPullback hp b
    let sTail := restrictCocartesianFamily hp b s' hs'
    obtain ⟨D, j, fTail, hbaseTail, hQ, hTail, _⟩ :=
      ih ht sTail (restrictCocartesianFamily_snd hp b s' hs')
    let C := ComposableArrows.precomp (F := D) j
    let G := isPushout_markedCovariantMappingSimplex_firstCoface C
    let E := markedPullbackFst hp b
    have overlap :
        ((flat.map (C.map (homOfLE (Fin.zero_le (δ.toOrderHom 0)))) ▷ sharp.obj Δ[n]) ≫
          markedCovariantMappingSimplexInitialProductMap (δ.toOrderHom.toFunctor ⋙ C)) ≫
            (fTail ≫ E) =
        (flat.obj (C.obj 0) ◁ sharp.map b) ≫ s' := by
      change ((flat.map j ▷ sharp.obj Δ[n]) ≫ markedCovariantMappingSimplexInitialProductMap D) ≫
        (fTail ≫ E) = _
      calc
        _ = sTail ≫ E := by simpa only [Category.assoc] using congrArg (· ≫ E) hTail
        _ = _ := restrictCocartesianFamily_fst hp b s' hs'
    let f := G.desc (fTail ≫ E) s' overlap
    have hFace : markedCovariantMappingSimplexMap C δ ≫ f = fTail ≫ E := G.inl_desc _ _ _
    have hInit : markedCovariantMappingSimplexInitialProductMap C ≫ f = s' := G.inr_desc _ _ _
    have hbase : f ≫ naturalCocartesianHom p hp = markedCovariantMappingSimplexProjection C := by
      apply G.hom_ext
      · change markedCovariantMappingSimplexMap C δ ≫ f ≫ naturalCocartesianHom p hp = _
        rw [← Category.assoc, hFace]
        change (fTail ≫ E) ≫ naturalCocartesianHom p hp = _
        have hE : E ≫ naturalCocartesianHom p hp =
            naturalCocartesianHom t ht ≫ sharp.map b := markedPullbackFst_over hp b
        rw [Category.assoc, hE, ← Category.assoc, hbaseTail, markedMap_projection]
        rfl
      · change markedCovariantMappingSimplexInitialProductMap C ≫ f ≫ naturalCocartesianHom p hp = _
        rw [← Category.assoc, hInit]
        change s' ≫ naturalCocartesianHom p hp = _
        exact hs'.trans (markedInitialProduct_projection C).symm
    have hT : trivialKanFibrations
        (covariantMappingSimplexFiberComparison C p f.hom (congrArg Hom.hom hbase) 0) := by
      rw [comparison_atInitialFiber C hp f hbase s' hs' hInit]
      change trivialKanFibrations (markedFamilyVertexMap (naturalCocartesianHom p hp)
        (markedInitialVertex (n + 1)) s' hs')
      exact hF.symm ▸ F.hp
    refine ⟨C, F.i, f, hbase, quasiEquivalence_of_fiberwise hp C f hbase ?_,
      ?_, F.hi, hT⟩
    · intro i
      refine Fin.cases (categoricalEquivalence_of_trivialKan hT) (fun k ↦ ?_) i
      have hc := fiberComparison_eq_of_commSq C p δ f.hom (congrArg Hom.hom hbase)
        fTail.hom hQ.overBase (congrArg Hom.hom hFace) k
      change categoricalEquivalences
        (covariantMappingSimplexFiberComparison C p f.hom (congrArg Hom.hom hbase) (δ.toOrderHom k))
      rw [← hc]
      exact categoricalEquivalences.comp_mem _ _ (hQ.fiberwise k) (categoricalEquivalences.of_isIso _)
    · rw [hInit]
      exact hExt

end

end HigherToposTheory.MarkedSSet
