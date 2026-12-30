module

public import HigherToposTheory.Chapter1.SmallObjectPreservation
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedObjectLabelRectification
public import HigherToposTheory.Chapter3.EnrichedModel.InvertibilityFibrantReduction
public import HigherToposTheory.Chapter3.EnrichedModel.StrictEquivalenceLifts

/-!
# Fibrant enriched categories and fibrations over fibrant targets

[HTT Theorem A.3.2.24](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=883),
April 2017, printed pp. 865–868. Let `S` be an excellent model category.

1. An `S`-enriched category is fibrant in `Cat_S` exactly when it is locally fibrant.
2. A functor `F : C → D` with `D` fibrant is a fibration exactly when it is a local
   fibration.

The statements use the model structure of HTT Proposition A.3.2.4 and the local fibrations
of Definition A.3.2.9, formed with the strong monoidal localization `homotopyBase S`.

For the "only if" direction of (2), the walking arrow of a trivial cofibration of `S` is a
trivial cofibration, and an equivalence lifts along the end inclusion of the cylinder `E` of
Remark A.3.2.15. For the converse, factor `F = p ∘ u` with `u` a trivial cofibration and `p`
a fibration and prove the lifting property (∗). As in the text, the objects that a
cofibration `G : A → B` adds are first moved into the image of `u`, through equivalences that
lie over a fixed object of `D` (Remark A.3.2.15). The last step of the text uses Lemma
A.3.2.26, which is refuted (Hub #2949). Instead, the small object argument for the walking
arrows of the generating trivial cofibrations factors `u` through a map that is bijective on
objects. Then the original maps of mapping objects suffice for the lift.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra MonoidalCategory MorphismProperty
open HigherToposTheory.EnrichedModel.ObjectFirst

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w u

attribute [local instance] enrichedCategory
set_option backward.isDefEq.respectTransparency false

/-! ### The lift on fixed object labels -/

section FixedLabels

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)]

variable {I J : Type w} {S T : I → V} {K L : J → V}
  (g : ∀ t, S t ⟶ T t) (j : ∀ t, K t ⟶ L t)
  (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
  (hJ : (ofHoms j).rlp = fibrations V) (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)

include hE hJ hV in
/-- Let `u : C → C'` be surjective on objects with weak equivalences on mapping objects, and
let `u ≫ p` have fibrations on mapping objects. Then every square from a cofibration `k` to
`u ≫ p` whose bottom map factors through `u` has a lift. The proof factors `u` by the small
object argument for the walking arrows of the generating trivial cofibrations `j`. -/
theorem liftWithOriginalObjectLabels [(weakEquivalences V).IsMonoidal]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V))
    {A B C C' D : EnrichedCat.{w,u,w} V} (k : A ⟶ B) [Cofibration k]
    (u : C ⟶ C') (p : C' ⟶ D) (hu : Function.Surjective u.obj)
    (huHom : ∀ x y : C, WeakEquivalence (u.map x y)) (hF : HasHomFibrations (u ≫ p))
    (a : A ⟶ C) (α : B ⟶ C') (hOld : k ≫ α = a ≫ u) :
    ∃ β : B ⟶ C, k ≫ β = a ∧ β ≫ (u ≫ p) = α ≫ p := by
  let Q := homCells j
  let : IsSmall.{w} Q := isSmall_ofHoms _
  obtain ⟨κ, hκ, hκsmall⟩ := ObjectProperty.le_isCardinalPresentable.{w}
    (ObjectProperty.ofObj (fun b : Q.toSet ↦ b.val.left))
  let d := smallObjectFactorization Q κ (fun b ↦ hκsmall _ ⟨b⟩)
  let i := d.i.app (Arrow.mk u)
  let q := d.p.app (Arrow.mk u)
  have hfac : i ≫ q = u := d.fac_app
  have hi : Q.rlp.llp i := weakSaturation_le (le_llp_rlp Q) _ (d.hi (Arrow.mk u))
  have hiObj : Function.Bijective i.obj := homCells_left_obj_bijective i j hi
  have hiT : trivialCofibrations (EnrichedCat.{w,u,w} V) i := by
    have h := (antitone_llp (antitone_rlp hWalk) _) hi
    rwa [trivialCofibrations_rlp, fibrations_llp] at h
  have hiW : enrichedWeakEquivalences V i := by
    rw [← hW]
    exact (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 hiT).2
  have hq : Q.rlp q := d.hp (Arrow.mk u)
  have hqHom (x y : d.Z.obj (Arrow.mk u)) : (ofHoms g).rlp (q.map x y) := by
    obtain ⟨a', rfl⟩ := hiObj.2 x
    obtain ⟨b', rfl⟩ := hiObj.2 y
    let : WeakEquivalence (i.map a' b') := hiW.1 a' b'
    let : WeakEquivalence (i.map a' b' ≫ q.map (i.obj a') (i.obj b')) := by
      change WeakEquivalence ((i ≫ q).map a' b')
      rw [hfac]
      exact huHom a' b'
    have hWq := weakEquivalence_of_precomp (i.map a' b') (q.map (i.obj a') (i.obj b'))
    have hFq := (homCells_rlp j q).1 hq (i.obj a') (i.obj b')
    rw [hJ] at hFq
    rw [← rlp_weakSaturation.{w}, hV, cofibrations_rlp]
    exact (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 hFq, hWq⟩
  have hqSurj : Function.Surjective q.obj := by
    intro y
    obtain ⟨x, hx⟩ := hu y
    exact ⟨i.obj x, (congrArg (fun F : C ⟶ C' ↦ F.obj x) hfac).trans hx⟩
  have hqT := (mixedGenerators_rlp g q).2 ⟨hqSurj, hqHom⟩
  rw [← rlp_weakSaturation.{w}, ← hE, cofibrations_rlp] at hqT
  let sq : CommSq (a ≫ i) k q α := ⟨by rw [Category.assoc, hfac, hOld]⟩
  have hk : (trivialFibrations (EnrichedCat.{w,u,w} V)).llp k := by
    rw [trivialFibrations_llp]
    exact (cofibration_iff _).1 inferInstance
  obtain ⟨l⟩ := ((hk q hqT).sq_hasLift sq).exists_lift
  have hFp : Q.rlp (u ≫ p) := (homCells_rlp j (u ≫ p)).2 fun x y ↦ by
    rw [hJ]
    exact (fibration_iff _).1 (hF x y)
  let sq' : CommSq (𝟙 C) i (u ≫ p) (q ≫ p) :=
    ⟨by rw [Category.id_comp, ← Category.assoc, hfac]⟩
  obtain ⟨r⟩ := ((hi _ hFp).sq_hasLift sq').exists_lift
  refine ⟨l.l ≫ r.l, ?_, ?_⟩
  · rw [← Category.assoc, l.fac_left, Category.assoc, r.fac_left, Category.comp_id]
  · rw [Category.assoc, r.fac_right, ← Category.assoc, l.fac_right]

include hE hJ hV in
/-- The lift of `liftWithOriginalObjectLabels` when the bottom map is given on objects by
chosen labels in `C`. Pulling the three categories back to the labels makes `u` bijective
on objects, and the original maps of mapping objects are kept. -/
private theorem liftAfterObjectRectification [(weakEquivalences V).IsMonoidal]
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V))
    {A B C C' D : EnrichedCat.{w,u,w} V} (k : A ⟶ B) [Cofibration k]
    (u : C ⟶ C') (p : C' ⟶ D) (huHom : ∀ x y : C, WeakEquivalence (u.map x y))
    (hF : HasHomFibrations (u ≫ p)) (a : A ⟶ C) (α : B ⟶ C') (hOld : k ≫ α = a ≫ u)
    (s : B → C) (ha : ∀ x : A, s (k.obj x) = a.obj x) (hα : ∀ b : B, u.obj (s b) = α.obj b) :
    ∃ β : B ⟶ C, k ≫ β = a ∧ β ≫ (u ≫ p) = α ≫ p := by
  let a' := intoLabels s a k.obj (funext fun x ↦ (ha x).symm)
  let α' := intoLabels (u.obj ∘ s) α id (funext fun b ↦ (hα b).symm)
  let U := onLabelMap s u
  let P := onLabelMap (u.obj ∘ s) p
  have hOld' : a' ≫ U = k ≫ α' := by
    apply labels_ext (u.obj ∘ s) (f := a' ≫ U) (g := k ≫ α') (fun _ ↦ rfl)
    rw [Category.assoc, onLabelMap_forget, ← Category.assoc a', intoLabels_forget, ← hOld,
      Category.assoc, intoLabels_forget]
  obtain ⟨β, hβα, hβP⟩ := liftWithOriginalObjectLabels g j hE hJ hV hW hWalk k U P
    (Function.surjective_id) (fun x y ↦ huHom (s x) (s y)) (fun x y ↦ hF (s x) (s y))
    a' α' hOld'.symm
  refine ⟨β ≫ reindexComparison s, ?_, ?_⟩
  · rw [← Category.assoc, hβα, intoLabels_forget]
  · calc
      (β ≫ reindexComparison s) ≫ u ≫ p =
          (β ≫ U ≫ P) ≫ reindexComparison (p.obj ∘ (u.obj ∘ s)) := by
            simp only [Category.assoc, U, P, onLabelMap_forget, onLabelMap_forget_assoc]
      _ = α' ≫ P ≫ reindexComparison (p.obj ∘ (u.obj ∘ s)) := by rw [hβP, Category.assoc]
      _ = α ≫ p := by
        dsimp only [P]
        rw [onLabelMap_forget, ← Category.assoc, intoLabels_forget]

end FixedLabels

/-! ### Fibrations induce fibrations of mapping objects -/

section HomFibrations

open WalkingArrow (Obj)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [ModelCategory (EnrichedCat.{w,u,w} V)]
  {I : Type w} {S T : I → V} {g : ∀ t, S t ⟶ T t}
  (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
  (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))

include hV hE in
/-- The generated cofibrations of A.3.2.4 are the class `enrichedCofibrations` described by
lifting, without any presentability hypothesis. -/
theorem cofibrations_eq_enrichedCofibrations :
    cofibrations (EnrichedCat.{w,u,w} V) = enrichedCofibrations V := by
  rw [← trivialFibrations_llp, enrichedCofibrations]
  congr 1
  ext C D F
  rw [enrichedCells_rlp_iff, ← cofibrations_rlp, hE, rlp_weakSaturation.{w}, mixedGenerators_rlp]
  refine and_congr_right fun _ ↦ forall₂_congr fun x y ↦ ?_
  rw [← rlp_weakSaturation.{w}, hV, cofibrations_rlp]

omit [ModelCategory V] in
include hE in
/-- The enriched point is cofibrant. -/
theorem isCofibrant_point : IsCofibrant (point.{w} V) := by
  apply (isCofibrant_iff_of_isInitial (addObject V) (EnrichedCoproducts.emptyIsInitial V)).2
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro B B' p hp
  have hp' : (mixedGenerators g).rlp p := by
    rw [← rlp_weakSaturation.{w}, ← hE, cofibrations_rlp]
    exact hp
  exact hp' (addObject V) ⟨none⟩

variable [(weakEquivalences V).IsMonoidal]
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)

include hV hE hW in
/-- The walking arrow of a trivial cofibration of the base is a trivial cofibration. -/
theorem trivialCofibration_walkingArrowMap {K L : V} (k : K ⟶ L)
    (hk : trivialCofibrations V k) :
    trivialCofibrations (EnrichedCat.{w,u,w} V) (walkingArrowMap.{w,w,u} k) := by
  obtain ⟨hc, hw⟩ := (mem_trivialCofibrations_iff k).1 hk
  refine (mem_trivialCofibrations_iff _).2 ⟨cofibration_walkingArrowMap hV hE k, ?_⟩
  rw [weakEquivalence_iff, hW]
  apply enrichedWeakEquivalences_of_surjective V (walkingArrowMap k)
  · rintro (_ | _)
    · exact ⟨Obj.source, rfl⟩
    · exact ⟨Obj.target, rfl⟩
  · rintro (_ | _) (_ | _)
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))
    · exact hw
    · change WeakEquivalence (initial.to (⊥_ V))
      rw [initialIsInitial.hom_ext (initial.to _) (𝟙 _)]
      infer_instance
    · exact (weakEquivalence_iff _).2 ((weakEquivalences V).id_mem (𝟙_ V))

include hV hE hW in
/-- Condition (i) of a local fibration for a fibration of the model of A.3.2.4: the walking
arrow of each trivial cofibration of the base is a trivial cofibration. -/
theorem hasHomFibrations_of_fibration {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    [Fibration F] : HasHomFibrations F := by
  intro x y
  rw [fibration_iff, ← trivialCofibrations_rlp]
  intro K L k hk
  have hwalk := (mem_trivialCofibrations_iff _).1 (trivialCofibration_walkingArrowMap hV hE hW k hk)
  let : Cofibration (walkingArrowMap.{w,w,u} k) := hwalk.1
  let : WeakEquivalence (walkingArrowMap.{w,w,u} k) := hwalk.2
  exact lifts_on_hom_of_lifts_walkingArrow F k inferInstance x y

include hV hE hW in
/-- Fibrant enriched categories are locally fibrant (`isFibrant_enrichedHom`). -/
private theorem isLocallyFibrant_of_isFibrant (C : EnrichedCat.{w,u,w} V) [IsFibrant C] :
    IsLocallyFibrant V C :=
  fun x y ↦ isFibrant_enrichedHom hV hE hW C x y

end HomFibrations

/-! ### Equivalences lift along fibrations -/

section Lifting

open WalkingArrow (Obj)
open FilteredEnrichedColimits (mapHom mapHom_comp mapHom_rfl)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal] [ModelCategory (EnrichedCat.{w,u,w} V)]
  {I : Type w} {S T : I → V} {g : ∀ t, S t ⟶ T t}
  (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
  (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))

include hV hE hW hProper hInv in
/-- Lift a functor `[1]_S → D` classifying an equivalence along a fibration `F` into a fibrant
`D`, with a prescribed source. The functor extends to the cylinder `E` of Remark A.3.2.15
(HTT Lemma A.3.5.3), and the end inclusion `[0] → E` is a trivial cofibration. -/
private theorem lift_invertible_classifier [IsCofibrant (𝟙_ V)]
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [Fibration F] [IsFibrant D]
    (x : C) (f : walkingArrow (𝟙_ V) ⟶ D) [IsIso (localizedClassifiedEdge f)]
    (hx : F.obj x = f.obj Obj.source) :
    ∃ l : walkingArrow (𝟙_ V) ⟶ C,
      l.obj Obj.source = x ∧ l ≫ F = f ∧ IsIso (localizedClassifiedEdge l) := by
  let q := factorizationData (cofibrations _) (trivialFibrations _) (walkingArrowToIsomorphism V)
  let : Cofibration q.i := (cofibration_iff _).2 q.hi
  let : WeakEquivalence q.p := (weakEquivalence_iff _).2 q.hp.2
  let Q := walkingCylinder hW q.i q.p
  let : Q.IsGood := walkingCylinder_isGood hW q.i q.p (cofibrations_eq_enrichedCofibrations hV hE)
  let : IsCofibrant (point.{w} V) := isCofibrant_point hE
  obtain ⟨k, hk⟩ := (localizedClassifiedEdge_isIso_iff_exists_extension hW hProper hInv q.i q.p
    q.fac f).1 inferInstance
  have hSq : CommSq (selectObject V x) Q.i₀ F k := by
    constructor
    calc
      selectObject V x ≫ F = selectObject V (f.obj Obj.source) := by rw [selectObject_comp, hx]
      _ = Q.i₀ ≫ k := by
        change _ = (selectObject V _ ≫ q.i) ≫ k
        rw [Category.assoc, hk, selectObject_comp]
  obtain ⟨lift⟩ := (inferInstance : HasLiftingProperty Q.i₀ F).sq_hasLift hSq |>.exists_lift
  refine ⟨q.i ≫ lift.l, ?_, ?_, ?_⟩
  · exact congrArg (fun t : point V ⟶ C ↦ t.obj PUnit.unit) lift.fac_left
  · rw [Category.assoc, lift.fac_right, hk]
  · have he : IsIso (localizedClassifiedEdge (q.i ≫ q.p)) := by
      rw [q.fac]
      exact isIso_localizedClassifiedEdge_walkingArrowToIsomorphism
    let : IsIso (localizedClassifiedEdge q.i) :=
      (isIso_localizedClassifiedEdge_iff_of_weakEquivalence hW q.i q.p).1 he
    rw [localizedClassifiedEdge_comp]
    infer_instance

include hV hE hW hProper hInv in
/-- HTT Theorem A.3.2.24, proof of "only if": a fibration with fibrant target satisfies
condition (ii') of Remark A.3.2.10. -/
theorem hasEquivalenceLifts_of_fibration [IsCofibrant (𝟙_ V)]
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [Fibration F] [IsFibrant D] :
    HasEquivalenceLifts (homotopyBase V) F := by
  intro x y f hf
  let c : walkingArrow (𝟙_ V) ⟶ D := WalkingArrow.desc (𝟙_ V) (F.obj x) y f
  let : IsIso (localizedClassifiedEdge c) := hf
  obtain ⟨l, hx, hl, hlIso⟩ := lift_invertible_classifier hV hE hW hProper hInv F x c rfl
  subst x
  have hy : F.obj (l.obj Obj.target) = y :=
    congrArg (fun k : walkingArrow (𝟙_ V) ⟶ D ↦ k.obj Obj.target) hl
  refine ⟨l.obj Obj.target, hy, l.map Obj.source Obj.target, hlIso, ?_⟩
  change l.map Obj.source Obj.target ≫ mapHom F rfl hy = f
  have key := mapHom_comp hl (a := Obj.source) (b := Obj.target) rfl rfl rfl hy rfl rfl
  simp only [mapHom_rfl] at key
  exact key

include hV hE hW hProper hInv in
/-- HTT Theorem A.3.2.24 (2), "only if", in the model of A.3.2.4: a fibration into a fibrant
enriched category is a local fibration. -/
theorem isLocalFibration_of_fibration [IsCofibrant (𝟙_ V)]
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [Fibration F] [IsFibrant D] :
    IsLocalFibration (homotopyBase V) F :=
  (isLocalFibration_iff_hasEquivalenceLifts (homotopyBase V) F
    (isLocallyFibrant_of_isFibrant hV hE hW D)).2
    ⟨hasHomFibrations_of_fibration hV hE hW F,
      hasEquivalenceLifts_of_fibration hV hE hW hProper hInv F⟩

end Lifting

/-! ### The converse -/

/-- Lift the image of an isomorphism along the composite and compose with the inverse of the
lift. The resulting isomorphism lies over an identity. -/
theorem normalizeIsoOverBase {C E D : Type*} [Category* C] [Category* E] [Category* D]
    (u : C ⥤ E) (p : E ⥤ D) (hlift : OrdinaryCat.IsIsofibration (u ⋙ p))
    {x : C} {z : E} (e : u.obj x ≅ z) :
    ∃ (x' : C) (e' : u.obj x' ≅ z) (h : p.obj z = p.obj (u.obj x')),
      p.map e'.hom ≫ eqToHom h = 𝟙 (p.obj (u.obj x')) := by
  obtain ⟨x', h, g, hg⟩ := hlift x (p.obj z) (p.mapIso e)
  refine ⟨x', (u.mapIso g).symm ≪≫ e, h.symm, ?_⟩
  change p.map (u.map g.inv ≫ e.hom) ≫ eqToHom h.symm = _
  rw [p.map_comp, Category.assoc]
  change (u ⋙ p).map g.inv ≫ p.map e.hom ≫ eqToHom h.symm = _
  change (u ⋙ p).map g.hom ≫ eqToHom h = p.map e.hom at hg
  rw [← hg, Category.assoc, eqToHom_trans h h.symm, eqToHom_refl, Category.comp_id,
    ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id]
  exact (u ⋙ p).map_id x'

section Converse

open WalkingArrow (Obj)
open FilteredEnrichedColimits (castHom)

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]

/-- Each object `z` of `C'` is the target of an equivalence from an object `u(x)`, which
`p` sends to the identity of `p(z)`. This is the first step of the proof of (∗). -/
private theorem exists_equivalence_over [IsCofibrant (𝟙_ V)]
    {C C' D : EnrichedCat.{w,u,w} V} (u : C ⟶ C') (p : C' ⟶ D)
    (hu : enrichedWeakEquivalences V u) (hp : HasHomFibrations p) (hD : IsLocallyFibrant V D)
    (hF : IsLocalFibration (homotopyBase V) (u ≫ p)) (z : C') :
    ∃ (x : C) (a : 𝟙_ V ⟶ (u.obj x ⟶[V] z)), IsEnrichedEquivalence (homotopyBase V) a ∧
      WalkingArrow.desc (𝟙_ V) (u.obj x) z a ≫ p = identityEdge (p.obj z) := by
  obtain ⟨x, ⟨e⟩⟩ := ((enrichedWeakEquivalences_iff_homotopyFunctor u).1 hu).2.mem_essImage
    (homotopyObject (homotopyBase V) z)
  have hLifts : OrdinaryCat.IsIsofibration (forgetHo (u ≫ p)) := hF.isIsofibration
  rw [forgetHo_comp] at hLifts
  obtain ⟨x', e', h, he⟩ := normalizeIsoOverBase (forgetHo u) (forgetHo p) hLifts e
  let a₀ : C := x'
  let d := p.obj (u.obj a₀)
  have h' : p.obj z = d := h
  obtain ⟨a, ha, hpa⟩ := (lifts_homotopyIso_iff (homotopyBase V) p hp hD h' (eId V d)).1
    ⟨e', he.trans (homotopyArrow_eId (homotopyBase V) d).symm⟩
  refine ⟨a₀, a, ha, ?_⟩
  have hf : WalkingArrow.desc (𝟙_ V) (u.obj a₀) z a ≫ p = identityEdge d := by
    refine WalkingArrow.ext (𝟙_ V) rfl h' ?_
    change (a ≫ p.map (u.obj a₀) z) ≫ castHom rfl h' = eId V d
    rw [Category.assoc]
    exact hpa
  exact hf.trans (congrArg identityEdge h'.symm)

variable [ModelCategory (EnrichedCat.{w,u,w} V)] [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)]
  {I J : Type w} {S T : I → V} {K L : J → V} {g : ∀ t, S t ⟶ T t}
  (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
  (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
  (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
  (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
  (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))

include hJ hV hE hW hProper hInv in
/-- Assertion (∗) in the proof of HTT Theorem A.3.2.24. Let `F = u ≫ p` be a local
fibration with `u` a weak equivalence and `p` a fibration into a fibrant category. A square
from a cofibration `G` to `F` whose bottom map lifts through `u` has a lift. -/
private theorem liftAlongCofibration [IsCofibrant (𝟙_ V)]
    {A B C C' D : EnrichedCat.{w,u,w} V} [IsFibrant D] (G : A ⟶ B) [Cofibration G]
    (u : C ⟶ C') (p : C' ⟶ D) [Fibration p] (hu : enrichedWeakEquivalences V u)
    (hF : IsLocalFibration (homotopyBase V) (u ≫ p)) (v : A ⟶ C) (α : B ⟶ C')
    (w : G ≫ α = v ≫ u) :
    ∃ β : B ⟶ C, G ≫ β = v ∧ β ≫ (u ≫ p) = α ≫ p := by
  have hD := isLocallyFibrant_of_isFibrant hV hE hW D
  have hP := hasHomFibrations_of_fibration hV hE hW p
  choose x a ha haOver using fun b : Missing G ↦
    exists_equivalence_over u p hu hP hD hF (α.obj b.val)
  let q := factorizationData (cofibrations _) (trivialFibrations _) (walkingArrowToIsomorphism V)
  let : Cofibration q.i := (cofibration_iff _).2 q.hi
  let : WeakEquivalence q.p := (weakEquivalence_iff _).2 q.hp.2
  have hInvD : EnrichedDerivedInvertibility q.i :=
    (enrichedInvertibility_iff_derived hW hProper q.i q.p q.fac).1 hInv
  let Q := walkingCylinder hW q.i q.p
  let : Q.IsGood := walkingCylinder_isGood hW q.i q.p (cofibrations_eq_enrichedCofibrations hV hE)
  let : IsCofibrant (point.{w} V) := isCofibrant_point hE
  choose hX hY H using fun b : Missing G ↦
    nonempty_leftHomotopy_over_of_isEnrichedEquivalence hW q.i q.p q.fac hInvD p (a b) (ha b)
      (p.obj (α.obj b.val)) (haOver b)
  let H' (b : Missing G) := (H b).some
  have hStart (b : Missing G) : Q.i₁ ≫ (H' b).h.left = selectObject V (α.obj b.val) :=
    congrArg (fun t ↦ Over.Hom.left t) (H' b).h₁
  have hStop (b : Missing G) : Q.i₀ ≫ (H' b).h.left = selectObject V (u.obj (x b)) :=
    congrArg (fun t ↦ Over.Hom.left t) (H' b).h₀
  obtain ⟨_, hk, hBij, _⟩ := objectFirst_factorization G g hE
  let : Cofibration (remaining G) := hk
  obtain ⟨α', hαOld, hαOver, hαNew⟩ := rectifyAdjoinedLabels G p α (α ≫ p) rfl
    (fun b ↦ u.obj (x b)) (fun _ ↦ Q.toPrecylinder) (fun b ↦ (H' b).h.left)
    (fun b ↦ Over.w (H' b).h) hStart hStop
  let a' : adjoined G ⟶ C := EnrichedCoproducts.desc (objectFamily G)
    (fun | none => v | some b => selectObject V (x b))
  have hOld : old G ≫ a' = v := EnrichedCoproducts.ι_desc _ _ none
  have hNew (b : Missing G) : newPoint G b ≫ a' = selectObject V (x b) :=
    EnrichedCoproducts.ι_desc _ _ (some b)
  have hα' : remaining G ≫ α' = a' ≫ u := by
    apply EnrichedCoproducts.hom_ext (objectFamily G)
    intro t
    cases t with
    | none =>
      change old G ≫ remaining G ≫ α' = old G ≫ a' ≫ u
      rw [old_remaining_assoc, hαOld, w, ← Category.assoc, hOld]
    | some b =>
      change newPoint G b ≫ remaining G ≫ α' = newPoint G b ≫ a' ≫ u
      rw [newPoint_remaining_assoc, ← Category.assoc (newPoint G b), hNew]
      exact point_ext' (hαNew b)
  let s (b : B) : C := a'.obj ((hBij.2 b).choose)
  have hs (z : adjoined G) : s ((remaining G).obj z) = a'.obj z :=
    congrArg a'.obj (hBij.1 ((hBij.2 ((remaining G).obj z)).choose_spec))
  have hsOver (b : B) : u.obj (s b) = α'.obj b := by
    obtain ⟨z, rfl⟩ := hBij.2 b
    rw [hs]
    exact (congrArg (fun t : adjoined G ⟶ C' ↦ t.obj z) hα').symm
  have hWalk : homCells j ≤ trivialCofibrations (EnrichedCat.{w,u,w} V) := by
    rintro X Y f ⟨t⟩
    refine trivialCofibration_walkingArrowMap hV hE hW (j t) ?_
    rw [← fibrations_llp, ← hJ]
    exact le_llp_rlp _ _ ⟨t⟩
  obtain ⟨β, hβ, hβOver⟩ := liftAfterObjectRectification g j hE hJ hV hW hWalk
    (remaining G) u p hu.1 hF.1 a' α' hα' s hs hsOver
  refine ⟨β, ?_, hβOver.trans hαOver⟩
  rw [← old_remaining G, Category.assoc, hβ, hOld]

include hJ hV hE hW hProper hInv in
/-- HTT Theorem A.3.2.24 (2) in the model of A.3.2.4, for a base whose objects are all
cofibrant: a functor into a fibrant enriched category is a fibration exactly when it is a
local fibration. -/
theorem fibration_iff_isLocalFibration (allCofibrant : ∀ X : V, IsCofibrant X)
    {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D) [IsFibrant D] :
    Fibration F ↔ IsLocalFibration (homotopyBase V) F := by
  let := allCofibrant (𝟙_ V)
  constructor
  · intro hF
    exact isLocalFibration_of_fibration hV hE hW hProper hInv F
  · intro hF
    let q := factorizationData (trivialCofibrations _) (fibrations _) F
    let : Fibration q.p := (fibration_iff _).2 q.hp
    have hu : enrichedWeakEquivalences V q.i := by
      rw [← hW]
      exact (weakEquivalence_iff _).1 ((mem_trivialCofibrations_iff _).1 q.hi).2
    have hF' : IsLocalFibration (homotopyBase V) (q.i ≫ q.p) := q.fac.symm ▸ hF
    rw [fibration_iff, ← trivialCofibrations_rlp]
    intro A B G hG
    let := ((mem_trivialCofibrations_iff _).1 hG).1
    let := ((mem_trivialCofibrations_iff _).1 hG).2
    refine ⟨?_⟩
    intro v d sq
    let sq' : CommSq (v ≫ q.i) G q.p d := ⟨by rw [Category.assoc, q.fac, sq.w]⟩
    obtain ⟨l⟩ := (inferInstance : HasLiftingProperty G q.p).sq_hasLift sq' |>.exists_lift
    obtain ⟨β, hβ, hβOver⟩ := liftAlongCofibration j hJ hV hE hW hProper hInv G q.i q.p hu hF'
      v l.l l.fac_left
    exact CommSq.HasLift.mk' ⟨β, hβ, (by simpa only [q.fac, l.fac_right] using hβOver)⟩

end Converse

/-! ### The terminal enriched category -/

section Terminal

universe o

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]

/-- The one-object enrichment whose mapping object is a given terminal object of the base. -/
@[instance_reducible] def terminalEnrichment {T : V} (hT : IsTerminal T) :
    EnrichedCategory V PUnit.{o + 1} where
  Hom _ _ := T
  id _ := hT.from _
  comp _ _ _ := hT.from _
  id_comp _ _ := hT.hom_ext _ _
  comp_id _ _ := hT.hom_ext _ _
  assoc _ _ _ _ := hT.hom_ext _ _

/-- The terminal enriched category. -/
def terminalEnrichedCat {T : V} (hT : IsTerminal T) : EnrichedCat.{w,u,o} V :=
  @EnrichedCat.of V _ _ PUnit.{o + 1} (terminalEnrichment hT)

/-- The functor to the terminal enriched category. -/
def terminalCollapse {T : V} (hT : IsTerminal T) (C : EnrichedCat.{w,u,o} V) :
    C ⟶ terminalEnrichedCat hT where
  obj _ := PUnit.unit
  map x y := hT.from (x ⟶[V] y)
  map_id _ := hT.hom_ext _ _
  map_comp _ _ _ := hT.hom_ext _ _

/-- `terminalEnrichedCat hT` is a terminal object of enriched categories. -/
def terminalEnrichedCat_isTerminal {T : V} (hT : IsTerminal T) :
    IsTerminal (terminalEnrichedCat hT : EnrichedCat.{w,u,o} V) := by
  refine IsTerminal.ofUniqueHom (terminalCollapse hT) fun C F ↦ ?_
  refine EnrichedFunctor.ext V (fun x ↦ ?_) (fun x y ↦ ?_)
  · exact Subsingleton.elim (show PUnit.{o + 1} from F.obj x) PUnit.unit
  · exact hT.hom_ext _ _

variable [ModelCategory V]

theorem terminalEnrichedCat_isLocallyFibrant {T : V} (hT : IsTerminal T) :
    IsLocallyFibrant V (terminalEnrichedCat.{w,u,o} hT) := fun _ _ ↦
  (isFibrant_iff_of_isTerminal (𝟙 T) hT).2 inferInstance

/-- An enriched category is locally fibrant exactly when its functor to the terminal enriched
category satisfies condition (i) of a local fibration. -/
theorem isLocallyFibrant_iff_hasHomFibrations_terminalCollapse {T : V} (hT : IsTerminal T)
    (C : EnrichedCat.{w,u,o} V) :
    IsLocallyFibrant V C ↔ HasHomFibrations (terminalCollapse hT C) :=
  forall₂_congr fun x y ↦ isFibrant_iff_of_isTerminal (hT.from (x ⟶[V] y)) hT

variable [(weakEquivalences V).IsMonoidal]

/-- The functor to the terminal enriched category satisfies condition (ii') of Remark
A.3.2.10: an equivalence lifts to the identity of its source. -/
theorem hasEquivalenceLifts_terminalCollapse {T : V} (hT : IsTerminal T)
    (C : EnrichedCat.{w,u,o} V) : HasEquivalenceLifts (homotopyBase V) (terminalCollapse hT C) :=
  fun x _ _ _ ↦ ⟨x, Subsingleton.elim (α := PUnit) _ _, eId V x,
    isEnrichedEquivalence_eId x, hT.hom_ext _ _⟩

/-- An enriched category is locally fibrant exactly when its functor to the terminal enriched
category is a local fibration. -/
theorem isLocallyFibrant_iff_isLocalFibration_terminalCollapse [IsCofibrant (𝟙_ V)]
    {T : V} (hT : IsTerminal T) (C : EnrichedCat.{w,u,o} V) :
    IsLocallyFibrant V C ↔ IsLocalFibration (homotopyBase V) (terminalCollapse hT C) := by
  rw [isLocalFibration_iff_hasEquivalenceLifts _ _ (terminalEnrichedCat_isLocallyFibrant hT),
    ← isLocallyFibrant_iff_hasHomFibrations_terminalCollapse]
  exact (and_iff_left (hasEquivalenceLifts_terminalCollapse hT C)).symm

end Terminal

/-! ### HTT Theorem A.3.2.24 (1) -/

section Fibrant

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [ModelCategory V] [(weakEquivalences V).IsMonoidal]
  [ModelCategory (EnrichedCat.{w,u,w} V)] [IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V)]
  {I J : Type w} {S T : I → V} {K L : J → V} {g : ∀ t, S t ⟶ T t}

/-- HTT Theorem A.3.2.24 (1) in the model of A.3.2.4, for a base whose objects are all
cofibrant: an enriched category is fibrant exactly when it is locally fibrant. Assertion (1)
is the case of (2) for the functor to the terminal enriched category. -/
theorem isFibrant_iff_isLocallyFibrant
    (j : ∀ t, K t ⟶ L t) (hJ : (ofHoms j).rlp = fibrations V)
    (hV : weakSaturation.{w} (ofHoms g) = cofibrations V)
    (hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators g))
    (hW : weakEquivalences (EnrichedCat.{w,u,w} V) = enrichedWeakEquivalences V)
    (hProper : IsLeftProper (EnrichedCat.{w,u,w} V)) (hInv : EnrichedInvertibility (V := V))
    (allCofibrant : ∀ X : V, IsCofibrant X) (C : EnrichedCat.{w,u,w} V) :
    IsFibrant C ↔ IsLocallyFibrant V C := by
  let := allCofibrant (𝟙_ V)
  let hT := terminalEnrichedCat_isTerminal.{w,u,w} (terminalIsTerminal (C := V))
  let : IsFibrant (terminalEnrichedCat.{w,u,w} (terminalIsTerminal (C := V))) :=
    (isFibrant_iff_of_isTerminal (𝟙 _) hT).2 inferInstance
  rw [isFibrant_iff_of_isTerminal (terminalCollapse terminalIsTerminal C) hT,
    fibration_iff_isLocalFibration j hJ hV hE hW hProper hInv allCofibrant,
    ← isLocallyFibrant_iff_isLocalFibration_terminalCollapse]

end Fibrant

/-! ### Excellent model categories -/

namespace IsExcellentModelCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [SymmetricCategory V]
  [ModelCategory V] (h : IsExcellentModelCategory V)
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal]

include h

/-- **HTT Theorem A.3.2.24 (2).** Let `S` be an excellent model category and `F : C → D` an
`S`-enriched functor, where `D` is a fibrant object of `Cat_S`. Then `F` is a fibration in
`Cat_S` if and only if `F` is a local fibration. -/
theorem fibration_iff_isLocalFibration {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    (hD : letI := h.enrichedModel; IsFibrant D) :
    (letI := h.enrichedModel; Fibration F) ↔ IsLocalFibration (homotopyBase V) F := by
  let := h.enrichedModel
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) :=
    EnrichedCocompleteness.locallyPresentable
  obtain ⟨I, A, B, i, J, hJs, hI, -, -, hJ⟩ := h.exists_generators
  obtain ⟨J', K, L, j, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} J).1 hJs
  have hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators i) :=
    h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm
  exact EnrichedModel.fibration_iff_isLocalFibration j hJ hI hE h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility h.allCofibrant F

/-- **HTT Theorem A.3.2.24 (1).** Let `S` be an excellent model category. An `S`-enriched
category `C` is a fibrant object of `Cat_S` if and only if it is locally fibrant, that is,
every mapping object of `C` is fibrant in `S`. -/
theorem isFibrant_iff_isLocallyFibrant (C : EnrichedCat.{w,u,w} V) :
    (letI := h.enrichedModel; IsFibrant C) ↔ IsLocallyFibrant V C := by
  let := h.enrichedModel
  have := h.isLocallyPresentable
  have := h.preservesColimits_tensorLeft
  have := h.preservesColimits_tensorRight
  have : IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) :=
    EnrichedCocompleteness.locallyPresentable
  obtain ⟨I, A, B, i, J, hJs, hI, -, -, hJ⟩ := h.exists_generators
  obtain ⟨J', K, L, j, rfl⟩ := (isSmall_iff_eq_ofHoms.{w} J).1 hJs
  have hE : cofibrations (EnrichedCat.{w,u,w} V) = weakSaturation.{w} (mixedGenerators i) :=
    h.enrichedModel_cofibrations.trans (weakSaturation_eq_enrichedCofibrations i hI).symm
  exact EnrichedModel.isFibrant_iff_isLocallyFibrant j hJ hI hE h.enrichedModel_weakEquivalences
    h.enrichedModel_isLeftProper h.enrichedModel_enrichedInvertibility h.allCofibrant C

/-- The "if" direction of HTT Theorem A.3.2.24 (1): a locally fibrant enriched category is
fibrant. -/
theorem isFibrant_of_isLocallyFibrant (C : EnrichedCat.{w,u,w} V) (hC : IsLocallyFibrant V C) :
    letI := h.enrichedModel; IsFibrant C :=
  (h.isFibrant_iff_isLocallyFibrant C).2 hC

omit [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft X)]
  [∀ X : V, PreservesColimit (Functor.empty.{0} V) (tensorRight X)]
  [(weakEquivalences V).IsMonoidal] in
/-- (A4) gives the pushout-product axioms used by the derived right-lax localization. -/
theorem monoidalModelPushoutProduct : MonoidalModelPushoutProduct V :=
  ⟨h.cofibration_pushoutProduct, h.weakEquivalence_pushoutProduct_left,
    h.weakEquivalence_pushoutProduct_right⟩

/-- HTT Theorem A.3.2.24 (2) with local fibrations formed with the derived right-lax
localization of Hub #3356. Since every object is cofibrant, it is the same condition. -/
theorem fibration_iff_isLocalFibration_derived {C D : EnrichedCat.{w,u,w} V} (F : C ⟶ D)
    (hD : letI := h.enrichedModel; IsFibrant D) :
    (letI := h.enrichedModel; Fibration F) ↔
      letI := h.monoidalModelPushoutProduct
      letI := h.allCofibrant (𝟙_ V)
      IsLocalFibration (DerivedMonoidalLocalization.homotopyBase V) F := by
  let := h.monoidalModelPushoutProduct
  let := h.allCofibrant (𝟙_ V)
  rw [isLocalFibration_derived_iff_strong h.allCofibrant]
  exact h.fibration_iff_isLocalFibration F hD

end IsExcellentModelCategory

end

end HigherToposTheory.EnrichedModel
