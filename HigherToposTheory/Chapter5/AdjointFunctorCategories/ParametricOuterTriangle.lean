module

public import HigherToposTheory.Chapter2.CocartesianEdges
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter5.AdjointFunctorCategories.RelativeOuterHorn
import HigherToposTheory.Chapter3.MarkedOppositeFamily
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import all LeanFormalizations.Quasicategories.LastOuterHornFilling

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory
open LeanFormalizations.Quasicategories (opEdgeMap)
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev J := (Δ[2] : SSet.{u})

private def reverseIso (K : SSet.{u}) (n : ℕ) : (K ⊗ (Δ[n] : SSet.{u})).op ≅ K.op ⊗ Δ[n] :=
  MarkedSSet.forget.mapIso (MarkedSSet.oppositeMarkedFamilyIso K n)

private def reverseEquiv (K X : SSet.{u}) (n : ℕ) :
    (K ⊗ (Δ[n] : SSet.{u}) ⟶ X) ≃ (K.op ⊗ (Δ[n] : SSet.{u}) ⟶ X.op) :=
  SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans (Iso.homCongr (reverseIso K n) (Iso.refl X.op))

private theorem reverse_apply {K X : SSet.{u}} {n : ℕ} (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ X) :
    reverseEquiv K X n a = (reverseIso K n).inv ≫ opFunctor.map a := by
  change (reverseIso K n).inv ≫ opFunctor.map a ≫ 𝟙 X.op = _
  rw [Category.comp_id]

private theorem reverse_postcomp {K X Y : SSet.{u}} {n : ℕ}
    (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ X) (p : X ⟶ Y) :
    reverseEquiv K Y n (a ≫ p) = reverseEquiv K X n a ≫ opFunctor.map p := by
  rw [reverse_apply, reverse_apply, Functor.map_comp, Category.assoc]

private theorem reverse_face {K X : SSet.{u}} {n : ℕ}
    (i : Fin (n+2)) (a : K ⊗ (Δ[n+1] : SSet.{u}) ⟶ X) :
    K.op ◁ stdSimplex.δ i ≫ reverseEquiv K X (n+1) a =
      reverseEquiv K X n (K ◁ stdSimplex.δ i.rev ≫ a) := by
  have h := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.oppositeMarkedFamilyIso_naturality (𝟙 K) (SimplexCategory.δ i.rev))
  rw [SimplexCategory.rev_map_δ, Fin.rev_rev] at h
  change opFunctor.map (𝟙 K ⊗ₘ stdSimplex.δ i.rev) ≫ (reverseIso K (n+1)).hom =
    (reverseIso K n).hom ≫ (𝟙 K.op ⊗ₘ stdSimplex.δ i) at h
  rw [id_tensorHom, id_tensorHom] at h
  rw [reverse_apply, reverse_apply, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ opFunctor.map a)
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

private theorem op_const_eq {A B : SSet.{u}} (v : B _⦋0⦌) :
    opFunctor.map (SSet.const v : A ⟶ B) = SSet.const (opObjEquiv.symm v) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private theorem reverse_intervalEdge {K X : SSet.{u}} (a : K ⊗ I ⟶ X) (x : K.op _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ reverseEquiv K X 1 a =
      opEdgeMap (IntervalCorrespondence.intervalEdge (opObjEquiv x) ≫ a) := by
  rw [reverse_apply, opEdgeMap, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ opFunctor.map a)
  rw [Iso.comp_inv_eq]
  apply CartesianMonoidalCategory.hom_ext
  · have h := congrArg MarkedSSet.Hom.hom (MarkedSSet.oppositeMarkedFamilyIso_hom_fst K 1)
    change (reverseIso K 1).hom ≫ fst K.op I = opFunctor.map (fst K I) ≫ 𝟙 _ at h
    rw [Category.comp_id] at h
    rw [Category.assoc, h, Category.assoc, ← Functor.map_comp]
    simp only [IntervalCorrespondence.intervalEdge, lift_fst]
    rw [op_const_eq, Equiv.symm_apply_apply, SSet.comp_const]
  · have h := congrArg MarkedSSet.Hom.hom (MarkedSSet.oppositeMarkedFamilyIso_hom_snd K 1)
    change (reverseIso K 1).hom ≫ snd K.op I =
      opFunctor.map (snd K I) ≫ (𝟙 _ ≫ (stdSimplex.opIso ⦋1⦌).hom) at h
    rw [Category.id_comp] at h
    rw [Category.assoc, h, Category.assoc, ← Functor.map_comp_assoc]
    simp only [IntervalCorrespondence.intervalEdge, lift_snd]
    rw [opFunctor.map_id, Category.id_comp, Iso.inv_hom_id]

private theorem reverse_param {A K X : SSet.{u}} (i : A ⟶ K) {n : ℕ}
    (a : K ⊗ (Δ[n] : SSet.{u}) ⟶ X) :
    reverseEquiv A X n ((i ▷ (Δ[n] : SSet.{u})) ≫ a) =
      (opFunctor.map i ▷ (Δ[n] : SSet.{u})) ≫ reverseEquiv K X n a := by
  have h := congrArg MarkedSSet.Hom.hom
    (MarkedSSet.oppositeMarkedFamilyIso_naturality i (𝟙 ⦋n⦌))
  change opFunctor.map (i ⊗ₘ stdSimplex.map (𝟙 ⦋n⦌)) ≫ (reverseIso K n).hom =
    (reverseIso A n).hom ≫ (opFunctor.map i ⊗ₘ stdSimplex.map (SimplexCategory.rev.map (𝟙 ⦋n⦌))) at h
  have hr : SimplexCategory.rev.map (𝟙 ⦋n⦌) = 𝟙 ⦋n⦌ := SimplexCategory.rev.map_id _
  have hs : stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 (Δ[n] : SSet.{u}) := stdSimplex.{u}.map_id _
  rw [hr, hs, tensorHom_id, tensorHom_id] at h
  rw [reverse_apply, reverse_apply, Functor.map_comp, ← Category.assoc, ← Category.assoc]
  apply congrArg (· ≫ opFunctor.map a)
  symm
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- Pointwise coCartesian initial edges fill a first outer triangle with a
simplicial parameter. The filler retains the given horn, the base, and a
partial triangle along an arbitrary parameter monomorphism. -/
public theorem fillRelativeFirstOuterTriangle {A K X S : SSet.{u}} {p : X ⟶ S}
    (i : A ⟶ K) [Mono i] (hp : IsCocartesianFibration p)
    (e b : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (t : K ⊗ (Δ[2] : SSet.{u}) ⟶ S)
    (v : A ⊗ (Δ[2] : SSet.{u}) ⟶ X)
    (he : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ e))
    (hstart : K ◁ stdSimplex.δ (1 : Fin 2) ≫ e = K ◁ stdSimplex.δ (1 : Fin 2) ≫ b)
    (heP : e ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ t)
    (hbP : b ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ t)
    (hvP : v ≫ p = (i ▷ (Δ[2] : SSet.{u})) ≫ t)
    (hve : A ◁ stdSimplex.δ (2 : Fin 3) ≫ v = (i ▷ (Δ[1] : SSet.{u})) ≫ e)
    (hvb : A ◁ stdSimplex.δ (1 : Fin 3) ≫ v = (i ▷ (Δ[1] : SSet.{u})) ≫ b) :
    ∃ U : K ⊗ (Δ[2] : SSet.{u}) ⟶ X, U ≫ p = t ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ U = e ∧ K ◁ stdSimplex.δ (1 : Fin 3) ≫ U = b ∧
      (i ▷ (Δ[2] : SSet.{u})) ≫ U = v := by
  let q := (ihom K.op).map (opFunctor.map p)
  have hp' : IsCartesianFibration (opFunctor.map p) := by
    rw [isCartesianFibration_iff_shared, ←
      LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations,
      ← isCocartesianFibration_iff_shared]
    exact hp
  let E := curry (reverseEquiv K X 1 e)
  let B := curry (reverseEquiv K X 1 b)
  let T := curry (reverseEquiv K S 2 t)
  have hE : ∀ x : K.op _⦋0⦌, IsCartesianEdge (opFunctor.map p) (E ≫ evalAtVertex x X.op) := by
    intro x
    rw [comp_evalAtVertex, uncurry_curry]
    change IsCartesianEdge (opFunctor.map p) (IntervalCorrespondence.intervalEdge x ≫ reverseEquiv K X 1 e)
    rw [reverse_intervalEdge]
    apply (isCartesianEdge_iff_shared _ _).2
    apply (LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op p _).1
    exact (isCocartesianEdge_iff_shared p _).1 (he (opObjEquiv x))
  have hMeet : stdSimplex.δ (0 : Fin 2) ≫ B = stdSimplex.δ (0 : Fin 2) ≫ E := by
    apply uncurry_injective
    simp only [B, E, uncurry_natural_left, uncurry_curry, reverse_face]
    exact congrArg (reverseEquiv K X 0) hstart.symm
  let P := horn₂₂.isPushout.{u}
  let a := P.desc B E hMeet
  have haB : horn₂₂.ι₀₂ ≫ a = B := P.inl_desc _ _ _
  have haE : horn₂₂.ι₁₂ ≫ a = E := P.inr_desc _ _ _
  have hBase (i : Fin 3) (v : K ⊗ I ⟶ X)
      (hv : v ≫ p = K ◁ stdSimplex.δ i.rev ≫ t) :
      curry (reverseEquiv K X 1 v) ≫ q = stdSimplex.δ i ≫ T := by
    apply uncurry_injective
    dsimp only [q, T]
    rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry, reverse_face,
      ← reverse_postcomp, hv]
  let sq : CommSq a (horn 2 2).ι q T := ⟨by
    apply P.hom_ext
    · rw [← Category.assoc, haB, ← Category.assoc, horn.ι_ι]
      exact hBase 1 b hbP
    · rw [← Category.assoc, haE, ← Category.assoc, horn.ι_ι]
      exact hBase 0 e heP⟩
  let W := curry (reverseEquiv A X 2 v)
  let i' := opFunctor.map i
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : Mono i' := by dsimp only [i']; infer_instance
  have hV (j : Fin 3) (w : K ⊗ I ⟶ X)
      (hw : A ◁ stdSimplex.δ j.rev ≫ v = (i ▷ I) ≫ w) :
      curry (reverseEquiv K X 1 w) ≫ (pre i').app X.op = stdSimplex.δ j ≫ W := by
    apply uncurry_injective
    dsimp only [W, i']
    rw [uncurry_pre_app, uncurry_natural_left, uncurry_curry, uncurry_curry, reverse_face,
      hw, reverse_param]
  have hW₁ : a ≫ (pre i').app X.op = (horn 2 2).ι ≫ W := by
    apply P.hom_ext
    · rw [← Category.assoc, haB, ← Category.assoc, horn.ι_ι]
      exact hV 1 b hvb
    · rw [← Category.assoc, haE, ← Category.assoc, horn.ι_ι]
      exact hV 0 e hve
  have hW₃ : W ≫ (ihom A.op).map (opFunctor.map p) = T ≫ (pre i').app S.op := by
    apply uncurry_injective
    dsimp only [W, T, i']
    rw [uncurry_natural_right, uncurry_pre_app, uncurry_curry, uncurry_curry,
      ← reverse_postcomp, hvP, reverse_param]
  obtain ⟨l, hL, hlW, hlT⟩ := fillRelativeCartesianOuterHorn i' hp' 0 a W T hW₁ sq.w hW₃
    (by intro x; rw [LeanFormalizations.Quasicategories.lastOuterHornFinalEdge_zero_eq, ← Category.assoc, haE]; exact hE x)
  have hL' : (horn 2 2).ι ≫ l = a := hL
  let U := (reverseEquiv K X 2).symm (uncurry l)
  have hU : reverseEquiv K X 2 U = uncurry l := Equiv.apply_symm_apply _ _
  refine ⟨U, (reverseEquiv K S 2).injective ?_, (reverseEquiv K X 1).injective ?_,
    (reverseEquiv K X 1).injective ?_, (reverseEquiv A X 2).injective ?_⟩
  · rw [reverse_postcomp, hU, ← uncurry_natural_right]
    exact (congrArg uncurry hlT).trans (uncurry_curry _)
  · change reverseEquiv K X 1 (K ◁ stdSimplex.δ (0 : Fin 3).rev ≫ U) = _
    rw [← reverse_face (0 : Fin 3), hU, ← uncurry_natural_left]
    have he' : stdSimplex.δ (0 : Fin 3) ≫ l = E := by
      rw [← horn.ι_ι (2 : Fin 3) 0 (by decide), Category.assoc, hL']
      exact haE
    rw [he', uncurry_curry]
  · change reverseEquiv K X 1 (K ◁ stdSimplex.δ (1 : Fin 3).rev ≫ U) = _
    rw [← reverse_face (1 : Fin 3), hU, ← uncurry_natural_left]
    have hb' : stdSimplex.δ (1 : Fin 3) ≫ l = B := by
      rw [← horn.ι_ι (2 : Fin 3) 1 (by decide), Category.assoc, hL']
      exact haB
    rw [hb', uncurry_curry]
  · rw [reverse_param, hU, ← uncurry_pre_app]
    exact (congrArg uncurry hlW).trans (uncurry_curry _)

/-- Absolute form of the pointwise coCartesian outer triangle filler. -/
public theorem fillParametricFirstOuterTriangle {K X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (e b : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (t : K ⊗ (Δ[2] : SSet.{u}) ⟶ S)
    (he : ∀ x : K _⦋0⦌, IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ e))
    (hstart : K ◁ stdSimplex.δ (1 : Fin 2) ≫ e = K ◁ stdSimplex.δ (1 : Fin 2) ≫ b)
    (heP : e ≫ p = K ◁ stdSimplex.δ (2 : Fin 3) ≫ t)
    (hbP : b ≫ p = K ◁ stdSimplex.δ (1 : Fin 3) ≫ t) :
    ∃ U : K ⊗ (Δ[2] : SSet.{u}) ⟶ X, U ≫ p = t ∧
      K ◁ stdSimplex.δ (2 : Fin 3) ≫ U = e ∧ K ◁ stdSimplex.δ (1 : Fin 3) ≫ U = b := by
  let i := (⊥ : K.Subcomplex).ι
  let h₂ := (Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight J)
  let h₁ := (Subcomplex.isInitialBot (X := K)).isInitialObj (tensorRight I)
  obtain ⟨U, hUP, hU₂, hU₁, _⟩ := fillRelativeFirstOuterTriangle i hp e b t (h₂.to X)
    he hstart heP hbP (h₂.hom_ext _ _) (h₁.hom_ext _ _) (h₁.hom_ext _ _)
  exact ⟨U, hUP, hU₂, hU₁⟩

end

end HigherToposTheory.AdjointFunctorCategories
