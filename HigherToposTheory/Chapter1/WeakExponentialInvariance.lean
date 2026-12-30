module

public import HigherToposTheory.Chapter1.WeakExponentials
public import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence

/-!
# Existence and invariance of weak exponentials

[HTT Remarks A.3.6.2, A.3.6.3 and A.3.6.4, p. 898]
(https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=916) (April 9, 2017).

* A.3.6.2: if `X` and `Y` are fibrant and `[X]` has an exponential by `[Y]` in the homotopy
  category, then a standard diagram `Z × Y ← P → X` with `P` cofibrant exhibits `Z` as a weak
  exponential of `X` by `Y`, and it represents the given exponential.
* A.3.6.3: whether a diagram exhibits a weak exponential is a property of the three maps
  `[P] → [Z]`, `[P] → [Y]`, `[P] → [X]` in the homotopy category, and this property is invariant
  under isomorphism. Hence it is unchanged when the diagram is replaced by a weakly equivalent one.
* A.3.6.4: the right adjoint `G` of a Quillen equivalence carries standard diagrams to standard
  diagrams, and it preserves and reflects the standard diagrams which exhibit weak exponentials.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits HomotopicalAlgebra
open MorphismProperty

namespace HigherToposTheory

universe v v' u u' w w' t t'

noncomputable section

/-! ### Exponential spans in an ordinary category -/

section ExponentialSpan

variable {H : Type w} [Category.{w'} H]

/-- A span `Z ←a– P –b→ Y` with a map `e : P ⟶ X` is exponential when `a` and `b` make `P` a
product of `Z` and `Y`, and `e` exhibits `Z` as an exponential of `X` by `Y` on this product. -/
def IsExponentialSpan {P Z Y X : H} (a : P ⟶ Z) (b : P ⟶ Y) (e : P ⟶ X) : Prop :=
  ∃ h : IsLimit (BinaryFan.mk a b), IsExponentialEvaluation h e

private def isLimitBinaryFanMk {Z Y : H} {c : BinaryFan Z Y} (hc : IsLimit c) :
    IsLimit (BinaryFan.mk c.fst c.snd) :=
  BinaryFan.isLimitMk (fun s ↦ hc.lift s) (fun s ↦ hc.fac s ⟨WalkingPair.left⟩)
    (fun s ↦ hc.fac s ⟨WalkingPair.right⟩) (fun s _ h₁ h₂ ↦ BinaryFan.IsLimit.hom_ext hc
      (h₁.trans (hc.fac s ⟨WalkingPair.left⟩).symm)
      (h₂.trans (hc.fac s ⟨WalkingPair.right⟩).symm))

/-- An exponential evaluation on a product cone, read as an exponential span. -/
theorem IsExponentialEvaluation.isExponentialSpan {Z Y X : H} {c : BinaryFan Z Y}
    {hc : IsLimit c} {ev : c.pt ⟶ X} (h : IsExponentialEvaluation hc ev) :
    IsExponentialSpan c.fst c.snd ev :=
  ⟨isLimitBinaryFanMk hc, fun _ d hd ↦ h d hd⟩

private theorem nonempty_isLimit_of_iso {P Z Y P' Z' Y' : H} {a : P ⟶ Z} {b : P ⟶ Y}
    {a' : P' ⟶ Z'} {b' : P' ⟶ Y'} (iP : P ≅ P') (iZ : Z ≅ Z') (iY : Y ≅ Y')
    (ha : a ≫ iZ.hom = iP.hom ≫ a') (hb : b ≫ iY.hom = iP.hom ≫ b')
    (h : IsLimit (BinaryFan.mk a b)) : Nonempty (IsLimit (BinaryFan.mk a' b')) := by
  have ha' : iP.inv ≫ a = a' ≫ iZ.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← ha, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hb' : iP.inv ≫ b = b' ≫ iY.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have fst (s : BinaryFan Z' Y') : h.lift (BinaryFan.mk (s.fst ≫ iZ.inv) (s.snd ≫ iY.inv)) ≫ a =
      s.fst ≫ iZ.inv := BinaryFan.IsLimit.lift_fst h _ _
  have snd (s : BinaryFan Z' Y') : h.lift (BinaryFan.mk (s.fst ≫ iZ.inv) (s.snd ≫ iY.inv)) ≫ b =
      s.snd ≫ iY.inv := BinaryFan.IsLimit.lift_snd h _ _
  refine ⟨BinaryFan.isLimitMk
    (fun s ↦ h.lift (BinaryFan.mk (s.fst ≫ iZ.inv) (s.snd ≫ iY.inv)) ≫ iP.hom)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m h₁ h₂ ↦ ?_)⟩
  · rw [Category.assoc, ← ha, reassoc_of% (fst s), Iso.inv_hom_id, Category.comp_id]
  · rw [Category.assoc, ← hb, reassoc_of% (snd s), Iso.inv_hom_id, Category.comp_id]
  · rw [← Iso.comp_inv_eq]
    apply BinaryFan.IsLimit.hom_ext h
    · refine Eq.trans ?_ (fst s).symm
      change (m ≫ iP.inv) ≫ a = _
      rw [Category.assoc, ha', reassoc_of% h₁]
    · refine Eq.trans ?_ (snd s).symm
      change (m ≫ iP.inv) ≫ b = _
      rw [Category.assoc, hb', reassoc_of% h₂]

private theorem IsExponentialSpan.of_iso {P Z Y X P' Z' Y' X' : H} {a : P ⟶ Z} {b : P ⟶ Y}
    {e : P ⟶ X} {a' : P' ⟶ Z'} {b' : P' ⟶ Y'} {e' : P' ⟶ X'}
    (iP : P ≅ P') (iZ : Z ≅ Z') (iY : Y ≅ Y') (iX : X ≅ X')
    (ha : a ≫ iZ.hom = iP.hom ≫ a') (hb : b ≫ iY.hom = iP.hom ≫ b')
    (he : e ≫ iX.hom = iP.hom ≫ e') (h : IsExponentialSpan a b e) :
    IsExponentialSpan a' b' e' := by
  obtain ⟨h, hev⟩ := h
  obtain ⟨h'⟩ := nonempty_isLimit_of_iso iP iZ iY ha hb h
  refine ⟨h', fun W d hd ↦ ?_⟩
  let d₀ : BinaryFan W Y := BinaryFan.mk d.fst (d.snd ≫ iY.inv)
  obtain ⟨hd₀⟩ : Nonempty (IsLimit d₀) := by
    exact nonempty_isLimit_of_iso (Iso.refl _) (Iso.refl _) iY.symm (by simp) (by simp)
      (isLimitBinaryFanMk hd)
  have key : exponentialComparison h' e' d =
      (Iso.homCongr (Iso.refl d.pt) iX) ∘ exponentialComparison h e d₀ ∘
        (Iso.homCongr (Iso.refl W) iZ.symm) := by
    funext f
    let l : d.pt ⟶ P := h.lift (BinaryFan.mk (d.fst ≫ f ≫ iZ.inv) (d.snd ≫ iY.inv))
    have l₁ : l ≫ a = d.fst ≫ f ≫ iZ.inv := BinaryFan.IsLimit.lift_fst h _ _
    have l₂ : l ≫ b = d.snd ≫ iY.inv := BinaryFan.IsLimit.lift_snd h _ _
    have hl : h'.lift (BinaryFan.mk (d.fst ≫ f) d.snd) = l ≫ iP.hom := by
      apply BinaryFan.IsLimit.hom_ext h'
      · refine (BinaryFan.IsLimit.lift_fst h' _ _).trans (Eq.symm ?_)
        change (l ≫ iP.hom) ≫ a' = d.fst ≫ f
        rw [Category.assoc, ← ha, reassoc_of% l₁, Iso.inv_hom_id, Category.comp_id]
      · refine (BinaryFan.IsLimit.lift_snd h' _ _).trans (Eq.symm ?_)
        change (l ≫ iP.hom) ≫ b' = d.snd
        rw [Category.assoc, ← hb, reassoc_of% l₂, Iso.inv_hom_id, Category.comp_id]
    have hr : (Iso.refl W).homCongr iZ.symm f = f ≫ iZ.inv := by simp
    change h'.lift (BinaryFan.mk (d.fst ≫ f) d.snd) ≫ e' = (Iso.refl d.pt).homCongr iX
      (h.lift (BinaryFan.mk (d.fst ≫ (Iso.refl W).homCongr iZ.symm f) (d.snd ≫ iY.inv)) ≫ e)
    rw [hr, hl]
    change (l ≫ iP.hom) ≫ e' = 𝟙 _ ≫ (l ≫ e) ≫ iX.hom
    rw [Category.id_comp, Category.assoc, Category.assoc, he]
  rw [key]
  exact (Equiv.bijective _).comp ((hev d₀ hd₀).comp (Equiv.bijective _))

/-- Exponential spans are invariant under isomorphism of diagrams. -/
theorem isExponentialSpan_iff_of_iso {P Z Y X P' Z' Y' X' : H} {a : P ⟶ Z} {b : P ⟶ Y}
    {e : P ⟶ X} {a' : P' ⟶ Z'} {b' : P' ⟶ Y'} {e' : P' ⟶ X'}
    (iP : P ≅ P') (iZ : Z ≅ Z') (iY : Y ≅ Y') (iX : X ≅ X')
    (ha : a ≫ iZ.hom = iP.hom ≫ a') (hb : b ≫ iY.hom = iP.hom ≫ b')
    (he : e ≫ iX.hom = iP.hom ≫ e') :
    IsExponentialSpan a b e ↔ IsExponentialSpan a' b' e' := by
  refine ⟨.of_iso iP iZ iY iX ha hb he, .of_iso iP.symm iZ.symm iY.symm iX.symm ?_ ?_ ?_⟩
  · simp [Iso.eq_inv_comp, ← reassoc_of% ha]
  · simp [Iso.eq_inv_comp, ← reassoc_of% hb]
  · simp [Iso.eq_inv_comp, ← reassoc_of% he]

variable {K : Type t} [Category.{t'} K] (E : H ⥤ K) [E.IsEquivalence]

private def mapBinaryFanIsLimitEquiv {P Z Y : H} (a : P ⟶ Z) (b : P ⟶ Y) :
    IsLimit (BinaryFan.mk a b) ≃ IsLimit (BinaryFan.mk (E.map a) (E.map b)) :=
  equivOfSubsingletonOfSubsingleton (fun h ↦ mapIsLimitOfPreservesOfIsLimit E a b h)
    (fun h ↦ isLimitOfReflectsOfMapIsLimit E a b h)

/-- An equivalence of categories preserves and reflects exponential spans. The test objects of
the target come from the source because the equivalence is essentially surjective. -/
theorem isExponentialSpan_map_iff [HasBinaryProducts H] {P Z Y X : H} (a : P ⟶ Z) (b : P ⟶ Y)
    (e : P ⟶ X) :
    IsExponentialSpan (E.map a) (E.map b) (E.map e) ↔ IsExponentialSpan a b e := by
  have key (h : IsLimit (BinaryFan.mk a b)) (h' : IsLimit (BinaryFan.mk (E.map a) (E.map b)))
      {W V : H} (p : V ⟶ W) (q : V ⟶ Y) :
      Function.Bijective (exponentialComparison h' (E.map e)
        (BinaryFan.mk (E.map p) (E.map q))) ↔
      Function.Bijective (exponentialComparison h e (BinaryFan.mk p q)) := by
    have hE {A B : H} : Function.Bijective (E.map : (A ⟶ B) → _) :=
      ⟨E.map_injective, E.map_surjective⟩
    have comm : exponentialComparison h' (E.map e) (BinaryFan.mk (E.map p) (E.map q)) ∘ E.map =
        E.map ∘ exponentialComparison h e (BinaryFan.mk p q) := by
      funext f
      simp only [Function.comp_apply, exponentialComparison, Functor.map_comp]
      refine congrArg (· ≫ E.map e) (BinaryFan.IsLimit.hom_ext h' ?_ ?_)
      · refine (BinaryFan.IsLimit.lift_fst h' _ _).trans ?_
        change E.map p ≫ E.map f = E.map _ ≫ E.map a
        rw [← Functor.map_comp, ← Functor.map_comp]
        exact congrArg E.map (BinaryFan.IsLimit.lift_fst h _ _).symm
      · refine (BinaryFan.IsLimit.lift_snd h' _ _).trans ?_
        change E.map q = E.map _ ≫ E.map b
        rw [← Functor.map_comp]
        exact congrArg E.map (BinaryFan.IsLimit.lift_snd h _ _).symm
    rw [← Function.Bijective.of_comp_iff _ hE, comm, Function.Bijective.of_comp_iff' hE]
  constructor
  · rintro ⟨h', hev⟩
    refine ⟨(mapBinaryFanIsLimitEquiv E a b).symm h', isExponentialEvaluation_of_cover _ _
      fun W ↦ ⟨W, Iso.refl W, BinaryFan.mk prod.fst prod.snd, prodIsProd W Y, ?_⟩⟩
    exact (key _ h' _ _).1 (hev _ (mapBinaryFanIsLimitEquiv E _ _ (prodIsProd W Y)))
  · rintro ⟨h, hev⟩
    refine ⟨mapBinaryFanIsLimitEquiv E a b h, isExponentialEvaluation_of_cover _ _ fun W ↦
      ⟨_, (E.objObjPreimageIso W).symm, BinaryFan.mk (E.map prod.fst) (E.map prod.snd),
        mapBinaryFanIsLimitEquiv E _ _ (prodIsProd (E.objPreimage W) Y), ?_⟩⟩
    exact (key h _ _ _).2 (hev _ (prodIsProd _ Y))

end ExponentialSpan

/-! ### Dependence on the homotopy category -/

variable {C : Type u} [Category.{v} C] [ModelCategory C]

local notation "Q[" C "]" => MorphismProperty.Q (weakEquivalences C)

private theorem isIso_Q {A B : C} (f : A ⟶ B) [WeakEquivalence f] : IsIso ((Q[C]).map f) :=
  (weakEquivalence_iff_localization_isIso f).1 inferInstance

/-- **HTT Remark A.3.6.3**, first sentence. Whether `Z × Y ←p– P –e→ X` exhibits `Z` as a weak
exponential of `X` by `Y` is a condition on the images `[P] → [Z]`, `[P] → [Y]` and `[P] → [X]`
in the homotopy category. -/
theorem exhibitsWeakExponential_iff_isExponentialSpan {P X Y Z : C} (p : P ⟶ Z ⨯ Y)
    (e : P ⟶ X) :
    ExhibitsWeakExponential p e ↔ IsExponentialSpan ((Q[C]).map (p ≫ prod.fst))
      ((Q[C]).map (p ≫ prod.snd)) ((Q[C]).map e) :=
  Iff.rfl

/-- **HTT Remark A.3.6.3**, first sentence. Two diagrams with isomorphic images in the homotopy
category exhibit weak exponentials simultaneously. -/
theorem exhibitsWeakExponential_iff_of_iso_localization {P X Y Z P' X' Y' Z' : C}
    {p : P ⟶ Z ⨯ Y} {e : P ⟶ X} {p' : P' ⟶ Z' ⨯ Y'} {e' : P' ⟶ X'}
    (iP : (Q[C]).obj P ≅ (Q[C]).obj P') (iZ : (Q[C]).obj Z ≅ (Q[C]).obj Z')
    (iY : (Q[C]).obj Y ≅ (Q[C]).obj Y') (iX : (Q[C]).obj X ≅ (Q[C]).obj X')
    (hZ : (Q[C]).map (p ≫ prod.fst) ≫ iZ.hom = iP.hom ≫ (Q[C]).map (p' ≫ prod.fst))
    (hY : (Q[C]).map (p ≫ prod.snd) ≫ iY.hom = iP.hom ≫ (Q[C]).map (p' ≫ prod.snd))
    (hX : (Q[C]).map e ≫ iX.hom = iP.hom ≫ (Q[C]).map e') :
    ExhibitsWeakExponential p e ↔ ExhibitsWeakExponential p' e' :=
  isExponentialSpan_iff_of_iso iP iZ iY iX hZ hY hX

/-- **HTT Remark A.3.6.3**, first sentence, for two diagrams on the same objects: if the maps to
`Z × Y` and to `X` become equal in the homotopy category, the diagrams exhibit weak exponentials
simultaneously. -/
theorem exhibitsWeakExponential_iff_of_localization_map_eq {P X Y Z : C} {p p' : P ⟶ Z ⨯ Y}
    {e e' : P ⟶ X} (hp : (Q[C]).map p = (Q[C]).map p') (he : (Q[C]).map e = (Q[C]).map e') :
    ExhibitsWeakExponential p e ↔ ExhibitsWeakExponential p' e' :=
  exhibitsWeakExponential_iff_of_iso_localization (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (Iso.refl _) (by simp [hp]) (by simp [hp]) (by simp [he])

/-- **HTT Remark A.3.6.3**, second sentence. A diagram may be replaced by a weakly equivalent
one: a natural weak equivalence between two diagrams preserves and reflects weak exponentials. -/
theorem exhibitsWeakExponential_iff_of_weakEquivalence {P X Y Z P' X' Y' Z' : C}
    {p : P ⟶ Z ⨯ Y} {e : P ⟶ X} {p' : P' ⟶ Z' ⨯ Y'} {e' : P' ⟶ X'}
    (i : P ⟶ P') (z : Z ⟶ Z') (y : Y ⟶ Y') (x : X ⟶ X')
    [WeakEquivalence i] [WeakEquivalence z] [WeakEquivalence y] [WeakEquivalence x]
    (hp : p ≫ prod.map z y = i ≫ p') (he : e ≫ x = i ≫ e') :
    ExhibitsWeakExponential p e ↔ ExhibitsWeakExponential p' e' := by
  have := isIso_Q i
  have := isIso_Q z
  have := isIso_Q y
  have := isIso_Q x
  refine exhibitsWeakExponential_iff_of_iso_localization (asIso ((Q[C]).map i))
    (asIso ((Q[C]).map z)) (asIso ((Q[C]).map y)) (asIso ((Q[C]).map x)) ?_ ?_ ?_
  · simp only [asIso_hom, ← Functor.map_comp, Category.assoc, ← reassoc_of% hp, prod.map_fst]
  · simp only [asIso_hom, ← Functor.map_comp, Category.assoc, ← reassoc_of% hp, prod.map_snd]
  · simp only [asIso_hom, ← Functor.map_comp, he]

/-! ### Standard diagrams -/

/-- **HTT Remark A.3.6.2**, the last two sentences. Let `X`, `Y`, `Z` be fibrant and let
`ev : [Z] × [Y] → [X]` be an exponential of `[X]` by `[Y]` in the homotopy category. For every
trivial fibration `p : P → Z × Y` with `P` cofibrant, `ev` is represented by a map `e : P → X`,
and the resulting diagram exhibits `Z` as a weak exponential of `X` by `Y`. -/
theorem exists_evaluation_exhibitsWeakExponential {P X Y Z : C} [IsFibrant X] [IsFibrant Y]
    [IsFibrant Z] [IsCofibrant P] (p : P ⟶ Z ⨯ Y) (hp : trivialFibrations C p)
    {c : BinaryFan ((Q[C]).obj Z) ((Q[C]).obj Y)} (hc : IsLimit c) (ev : c.pt ⟶ (Q[C]).obj X)
    (hev : IsExponentialEvaluation hc ev) :
    ∃ e : P ⟶ X, ExhibitsWeakExponential p e ∧
      (Q[C]).map e = hc.lift (BinaryFan.mk ((Q[C]).map (p ≫ prod.fst))
        ((Q[C]).map (p ≫ prod.snd))) ≫ ev := by
  have : WeakEquivalence p := ((mem_trivialFibrations_iff _).1 hp).2
  have hprod : PresentsHomotopyProduct (p ≫ prod.fst) (p ≫ prod.snd) := by
    rw [presentsHomotopyProduct_iff_weakEquivalence]
    convert this
    ext <;> simp
  obtain ⟨h⟩ := hprod
  obtain ⟨e, he⟩ := map_surjective_of_isLocalization (Q[C]) P X
    (hc.lift (BinaryFan.mk ((Q[C]).map (p ≫ prod.fst)) ((Q[C]).map (p ≫ prod.snd))) ≫ ev)
  refine ⟨e, ?_, he⟩
  let i := hc.conePointUniqueUpToIso h
  have h₁ : i.hom ≫ (Q[C]).map (p ≫ prod.fst) = c.fst :=
    hc.conePointUniqueUpToIso_hom_comp h ⟨WalkingPair.left⟩
  have h₂ : i.hom ≫ (Q[C]).map (p ≫ prod.snd) = c.snd :=
    hc.conePointUniqueUpToIso_hom_comp h ⟨WalkingPair.right⟩
  refine (isExponentialSpan_iff_of_iso i (Iso.refl _) (Iso.refl _) (Iso.refl _)
    (by rw [Iso.refl_hom, Category.comp_id, h₁]) (by rw [Iso.refl_hom, Category.comp_id, h₂])
    ?_).1 hev.isExponentialSpan
  rw [Iso.refl_hom, Category.comp_id, he, ← Category.assoc]
  refine (Category.id_comp ev).symm.trans (congrArg (· ≫ ev) (BinaryFan.IsLimit.hom_ext hc ?_ ?_))
  · rw [Category.id_comp, Category.assoc]
    exact (h₁.symm.trans (congrArg (i.hom ≫ ·) (BinaryFan.IsLimit.lift_fst hc _ _).symm))
  · rw [Category.id_comp, Category.assoc]
    exact (h₂.symm.trans (congrArg (i.hom ≫ ·) (BinaryFan.IsLimit.lift_snd hc _ _).symm))

/-- **HTT Remark A.3.6.2.** Let `X` and `Y` be fibrant, and let `ev : D × [Y] → [X]` be an
exponential of `[X]` by `[Y]` in the homotopy category. There are a fibrant object `Z` with
`[Z] ≅ D` and a standard diagram `Z × Y ← P → X` with `P` cofibrant which exhibits `Z` as a weak
exponential of `X` by `Y` and whose image in the homotopy category is the given exponential. -/
theorem exists_standardWeakExponentialSpan (X Y : C) [IsFibrant X] [IsFibrant Y]
    {D : (weakEquivalences C).Localization} {c : BinaryFan D ((Q[C]).obj Y)} (hc : IsLimit c)
    (ev : c.pt ⟶ (Q[C]).obj X) (hev : IsExponentialEvaluation hc ev) :
    ∃ (Z : C) (E : StandardWeakExponentialSpan X Y Z) (z : (Q[C]).obj Z ≅ D)
      (i : (Q[C]).obj E.P ≅ c.pt), IsCofibrant E.P ∧
      ExhibitsWeakExponential E.projection E.evaluation ∧
      i.hom ≫ c.fst = (Q[C]).map (E.projection ≫ prod.fst) ≫ z.hom ∧
      i.hom ≫ c.snd = (Q[C]).map (E.projection ≫ prod.snd) ∧
      i.hom ≫ ev = (Q[C]).map E.evaluation := by
  obtain ⟨Z, _, ⟨z⟩⟩ := exists_fibrant_iso_localization D
  obtain ⟨hc', hev'⟩ := (isExponentialSpan_iff_of_iso (a' := c.fst ≫ z.inv) (b' := c.snd)
    (e' := ev) (Iso.refl _) z.symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) (by simp)).1
    hev.isExponentialSpan
  let fac := MorphismProperty.factorizationData (cofibrations C) (trivialFibrations C)
    (initial.to (Z ⨯ Y))
  have hcof : Cofibration fac.i := (cofibration_iff _).2 fac.hi
  have : IsCofibrant fac.Z := by
    rw [isCofibrant_iff_of_isInitial fac.i initialIsInitial]
    exact hcof
  obtain ⟨e, he, hQ⟩ := exists_evaluation_exhibitsWeakExponential fac.p fac.hp hc' ev hev'
  have h := he.choose
  let i := h.conePointUniqueUpToIso hc'
  have h₁ : i.hom ≫ c.fst ≫ z.inv = (Q[C]).map (fac.p ≫ prod.fst) :=
    h.conePointUniqueUpToIso_hom_comp hc' ⟨WalkingPair.left⟩
  have h₂ : i.hom ≫ c.snd = (Q[C]).map (fac.p ≫ prod.snd) :=
    h.conePointUniqueUpToIso_hom_comp hc' ⟨WalkingPair.right⟩
  refine ⟨Z, ⟨fac.Z, fac.p, e, inferInstance, inferInstance, inferInstance, fac.hp⟩, z, i,
    this, he, ?_, h₂, hQ.symm⟩
  rw [← h₁]
  simp

/-! ### Quillen equivalences -/

section QuillenEquivalence

variable {D : Type u'} [Category.{v'} D] [ModelCategory D] {F : C ⥤ D} {G : D ⥤ C}
  {adj : F ⊣ G} (q : IsQuillenAdjunction adj)

/-- The right adjoint of a Quillen equivalence preserves and reflects weak exponentials for
diagrams of fibrant objects. The first leg is `G P → G (Z × Y) → G Z × G Y`. -/
theorem exhibitsWeakExponential_map_iff_of_fibrant (hq : q.leftDerived.IsEquivalence)
    {P X Y Z : D} [IsFibrant P] [IsFibrant X] [IsFibrant Y] [IsFibrant Z] (p : P ⟶ Z ⨯ Y)
    (e : P ⟶ X) :
    ExhibitsWeakExponential (G.map p ≫ prodComparison G Z Y) (G.map e) ↔
      ExhibitsWeakExponential p e := by
  have : q.rightDerived.IsEquivalence := q.left_isEquivalence_iff_right.1 hq
  have : HasBinaryProducts (weakEquivalences D).Localization := hasBinaryProducts_localization
  rw [exhibitsWeakExponential_iff_isExponentialSpan p e,
    ← isExponentialSpan_map_iff q.rightDerived]
  refine isExponentialSpan_iff_of_iso (asIso (q.rightComparison.app P))
    (asIso (q.rightComparison.app Z)) (asIso (q.rightComparison.app Y))
    (asIso (q.rightComparison.app X)) ?_ ?_ (q.rightComparison.naturality e)
  · rw [Category.assoc, prodComparison_fst, ← Functor.map_comp]
    exact q.rightComparison.naturality (p ≫ prod.fst)
  · rw [Category.assoc, prodComparison_snd, ← Functor.map_comp]
    exact q.rightComparison.naturality (p ≫ prod.snd)

namespace StandardWeakExponentialSpan

variable {X Y Z : D} (E : StandardWeakExponentialSpan X Y Z)

include q in
/-- The diagram `G Z × G Y ← G P → G X` associated with a standard diagram by a right Quillen
functor `G`. It is again standard. -/
@[simps P projection evaluation]
def mapRightQuillen : StandardWeakExponentialSpan (G.obj X) (G.obj Y) (G.obj Z) where
  P := G.obj E.P
  projection := G.map E.projection ≫ prodComparison G Z Y
  evaluation := G.map E.evaluation
  fibrantX := by have := E.fibrantX; exact q.isFibrant_obj X
  fibrantY := by have := E.fibrantY; exact q.isFibrant_obj Y
  fibrantZ := by have := E.fibrantZ; exact q.isFibrant_obj Z
  trivialProjection := by
    have : PreservesLimitsOfSize.{0, 0} G := adj.rightAdjoint_preservesLimits
    have h : trivialFibrations C (G.map E.projection) := by
      rw [← cofibrations_rlp]
      intro A B i hi
      apply (adj.hasLiftingProperty_iff i E.projection).mp
      have hE := E.trivialProjection
      rw [← cofibrations_rlp] at hE
      exact hE _ (q.map_cofibration i hi)
    exact (MorphismProperty.cancel_right_of_respectsIso _ _ _).2 h

/-- **HTT Remark A.3.6.4.** Let `F ⊣ G` be a Quillen equivalence from `C` to `D`. A standard
diagram `Z × Y ← P → X` in `D` exhibits `Z` as a weak exponential of `X` by `Y` if and only if
the associated diagram `G Z × G Y ← G P → G X` exhibits `G Z` as a weak exponential of `G X` by
`G Y` in `C`. -/
theorem exhibitsWeakExponential_map_iff (hq : q.leftDerived.IsEquivalence) :
    ExhibitsWeakExponential E.projection E.evaluation ↔
      ExhibitsWeakExponential (G.map E.projection ≫ prodComparison G Z Y)
        (G.map E.evaluation) := by
  have := E.fibrantX
  have := E.fibrantY
  have := E.fibrantZ
  have : Fibration E.projection := ((mem_trivialFibrations_iff _).1 E.trivialProjection).1
  have : IsFibrant (Z ⨯ Y) := isFibrant_of_fibration (prod.fst : Z ⨯ Y ⟶ Z)
  have : IsFibrant E.P := isFibrant_of_fibration E.projection
  exact (exhibitsWeakExponential_map_iff_of_fibrant q hq E.projection E.evaluation).symm

end StandardWeakExponentialSpan

end QuillenEquivalence

end

end HigherToposTheory
