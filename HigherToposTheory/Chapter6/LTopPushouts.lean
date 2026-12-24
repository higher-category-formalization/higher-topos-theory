module

public import HigherToposTheory.Chapter6.LTopCoherentNerve
public import HigherToposTheory.Chapter6.SliceTopoi
public import HigherToposTheory.Chapter6.StrictPushoutSquares
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SimplicialModelUniverseTransport
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Strict pushout squares in `LTop`

A commutative square of ∞-topoi and inverse image functors
```
  X ⟶ M
  ↓    ↓
  Y ⟶ D
```
gives a square `lTopSquare` in `LTop`. Suppose that for every ∞-topos `Z` the restriction from the
mapping space `inverseImageCore M Z` to `inverseImageCore X Z` is a Kan fibration, and that
`inverseImageCore D Z` is equivalent to the strict pullback of the mapping spaces from `M` and `Y`.
Then the square is a pushout square of `LTop` (`isPushoutSquare_lTopSquare`).

`LTopStrict` is the ordinary category of ∞-topoi and inverse image functors which underlies the
simplicial category `lTopSimplicial`.
-/

@[expose] public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

/-- The underlying category of the simplicial category of ∞-topoi and inverse image functors. -/
abbrev LTopStrict := ForgetEnrichment SSet.{u + 2} lTopSimplicial.{u}

/-- An ∞-topos as an object of `LTopStrict`. -/
def LTopStrict.of {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) : LTopStrict.{u} :=
  (⟨⟨X, IsInfinityTopos.quasicategory_ambient hX⟩, hX⟩ : lTopSubcategory.{u}.Obj)

/-- An inverse image functor as a morphism of `LTopStrict`. -/
def LTopStrict.hom {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} (hf : IsInverseImageFunctor f) :
    X ⟶ Y :=
  (eHomEquiv SSet.{u + 2}).symm (lTopArrow hf)

theorem LTopStrict.eHomEquiv_hom {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) :
    eHomEquiv SSet.{u + 2} (LTopStrict.hom hf) = lTopArrow hf := by
  unfold LTopStrict.hom
  exact Equiv.apply_symm_apply _ _

theorem LTopStrict.hom_id (X : LTopStrict.{u}) (h : IsInverseImageFunctor (𝟙 X.val.1)) :
    LTopStrict.hom h = 𝟙 X := by
  apply (eHomEquiv SSet.{u + 2}).injective
  exact (LTopStrict.eHomEquiv_hom h).trans
    ((lTopArrow_id X h).trans (eHomEquiv_id SSet.{u + 2} X).symm)

theorem LTopStrict.hom_comp {X Y Z : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1} {g : Y.val.1 ⟶ Z.val.1}
    (hf : IsInverseImageFunctor f) (hg : IsInverseImageFunctor g) :
    LTopStrict.hom hf ≫ LTopStrict.hom hg = LTopStrict.hom (X := X) (Y := Z) (hf.comp hg) := by
  apply (eHomEquiv SSet.{u + 2}).injective
  refine (eHomEquiv_comp SSet.{u + 2} _ _).trans (Eq.trans ?_ (LTopStrict.eHomEquiv_hom _).symm)
  refine Eq.trans ?_ (lTopArrow_comp hf hg)
  exact congrArg₂ (fun a b ↦ (λ_ _).inv ≫ (a ⊗ₘ b) ≫ eComp SSet.{u + 2} X Y Z)
    (LTopStrict.eHomEquiv_hom hf)
    (LTopStrict.eHomEquiv_hom hg)

theorem LTopStrict.eHomWhiskerRight_hom {X Y : LTopStrict.{u}} {f : X.val.1 ⟶ Y.val.1}
    (hf : IsInverseImageFunctor f) (Z : LTopStrict.{u}) :
    eHomWhiskerRight SSet.{u + 2} (LTopStrict.hom hf) Z ≫ (lTopHomIso X Z).hom =
      (lTopHomIso Y Z).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (inverseImageCoreRestriction hf Z.val.1) := by
  refine Eq.trans ?_ (lTopArrow_eComp_lTopHomIso hf Z)
  exact congrArg (fun a ↦ ((λ_ _).inv ≫ a ▷ _ ≫ eComp SSet.{u + 2} X Y Z) ≫ (lTopHomIso X Z).hom)
    (LTopStrict.eHomEquiv_hom hf)

/-- A strictly commutative square of ∞-topoi and inverse image functors, as a square in `LTop`. The
functor `g` is the edge from `(0, 0)` to `(1, 0)` and `i` is the edge from `(0, 0)` to `(0, 1)`. -/
def lTopSquare {X Y M D : LTopStrict.{u}} {g : X.val.1 ⟶ Y.val.1} {i : X.val.1 ⟶ M.val.1}
    {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1} (hg : IsInverseImageFunctor g)
    (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r) (hk : IsInverseImageFunctor k)
    (w : g ≫ r = i ≫ k) : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}) :=
  (squareIsoNerve.hom ≫ nerveMap (commSquareDiagram (LTopStrict.hom hg) (LTopStrict.hom hi)
    (LTopStrict.hom hr) (LTopStrict.hom hk) (by
      rw [LTopStrict.hom_comp, LTopStrict.hom_comp]
      simp only [w])) ≫ ordinaryToSimplicialNerve LTopStrict.{u}) ≫ lTopNerveIso.hom

private theorem fibration_of_iso {K L K' L' : SSet.{u}} {p : K ⟶ L} {p' : K' ⟶ L'} (e : K' ≅ K)
    (e' : L' ≅ L) (h : p' ≫ e'.hom = e.hom ≫ p) (hp : Fibration p) : Fibration p' := by
  have h' : p' = e.hom ≫ p ≫ e'.inv := by rw [← Category.assoc, ← h, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]
  rw [h']
  infer_instance

private theorem isPullback_of_isos {C : Type*} [Category* C] {Q K L M K' L' M' : C} {q₁ : Q ⟶ K'}
    {q₂ : Q ⟶ L'} {a : K ⟶ M} {b : L ⟶ M} {a' : K' ⟶ M'} {b' : L' ⟶ M'} (h : IsPullback q₁ q₂ a' b')
    (eK : K ≅ K') (eL : L ≅ L') (eM : M ≅ M') (ha : a ≫ eM.hom = eK.hom ≫ a')
    (hb : b ≫ eM.hom = eL.hom ≫ b') : IsPullback (q₁ ≫ eK.inv) (q₂ ≫ eL.inv) a b := by
  refine .of_iso h (Iso.refl _) eK.symm eL.symm eM.symm ?_ ?_ ?_ ?_
  · simp
  · simp
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, ha, Iso.inv_hom_id_assoc]
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hb, Iso.inv_hom_id_assoc]

private theorem isPullback_uliftFunctor {P K L M : SSet.{u}} {f : P ⟶ K} {g : P ⟶ L} {a : K ⟶ M}
    {b : L ⟶ M} (h : IsPullback f g a b) :
    IsPullback ((SSet.uliftFunctor.{u + 1, u}).map f) ((SSet.uliftFunctor.{u + 1, u}).map g)
      ((SSet.uliftFunctor.{u + 1, u}).map a) ((SSet.uliftFunctor.{u + 1, u}).map b) := by
  have : CategoryTheory.Limits.PreservesFiniteLimits (SSet.uliftFunctor.{u + 1, u}) := by
    unfold SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  exact h.map _

private theorem hasSimplicialHomotopyInverse_iso_ulift {H : SSet.{u + 1}} {H' Q : SSet.{u}}
    (hH : H.KanComplex) (e : H ≅ (SSet.uliftFunctor.{u + 1, u}).obj H') [H'.KanComplex]
    [Q.KanComplex] {c : H' ⟶ Q} (hc : HasSimplicialHomotopyInverse c) :
    HasSimplicialHomotopyInverse (e.hom ≫ (SSet.uliftFunctor.{u + 1, u}).map c) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).1
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hc)))

private theorem comp_of_isos {C : Type*} [Category* C] {H H' Q K K' : C} {c : H' ⟶ Q} {q : Q ⟶ K'}
    {k : H ⟶ K} {k' : H' ⟶ K'} (eH : H ≅ H') (eK : K ≅ K') (hk : k ≫ eK.hom = eH.hom ≫ k')
    (hc : c ≫ q = k') : (eH.hom ≫ c) ≫ q ≫ eK.inv = k := by
  rw [Category.assoc, ← Category.assoc c, hc, ← Category.assoc, ← hk, Category.assoc,
    Iso.hom_inv_id, Category.comp_id]

/-- **Strict pushout squares in `LTop`.** Let `g : X ⟶ Y`, `i : X ⟶ M`, `r : Y ⟶ D` and `k : M ⟶ D`
be inverse image functors between ∞-topoi with `g ≫ r = i ≫ k`. The square is a pushout square in
`LTop` if for every ∞-topos `Z` the composition with `i` is a Kan fibration of mapping spaces to `Z`
and the mapping space from `D` is equivalent to the strict pullback of the mapping spaces from `M`
and `Y` over the one from `X`. -/
theorem isPushoutSquare_lTopSquare {X Y M D : LTopStrict.{u}} {g : X.val.1 ⟶ Y.val.1}
    {i : X.val.1 ⟶ M.val.1} {r : Y.val.1 ⟶ D.val.1} {k : M.val.1 ⟶ D.val.1}
    (hg : IsInverseImageFunctor g) (hi : IsInverseImageFunctor i) (hr : IsInverseImageFunctor r)
    (hk : IsInverseImageFunctor k) (w : g ≫ r = i ≫ k)
    (hfib : ∀ {Z : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Z →
      Fibration (inverseImageCoreRestriction hi Z))
    (hpb : ∀ {Z : SSet.{u + 1}}, IsInfinityTopos.{u, u + 1} Z →
      ∃ c : inverseImageCore D.val.1 Z ⟶
          pullback (inverseImageCoreRestriction hi Z) (inverseImageCoreRestriction hg Z),
        HasSimplicialHomotopyInverse c ∧
        c ≫ pullback.fst _ _ = inverseImageCoreRestriction hk Z ∧
        c ≫ pullback.snd _ _ = inverseImageCoreRestriction hr Z) :
    IsPushoutSquare (lTopSquare hg hi hr hk w) := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  have : (simplicialNerveFunctor.obj lTopSimplicial.{u}).Quasicategory :=
    @SimplicialNerve.quasicategory LTopStrict.{u} _ _ kanComplex_lTopSimplicial_hom
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  have he : SimplicialMap.IsCategoricalEquivalence lTopNerveIso.{u}.hom :=
    .of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  refine (iff_of_eq (congrArg IsColimitDiagram (Category.assoc _ _ _).symm)).2
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence he _).2 ?_)
  refine isPushoutSquare_commSquareDiagram kanComplex_lTopSimplicial_hom _ (fun Z ↦ ?_) fun Z ↦ ?_
  · have := hfib Z.property
    exact fibration_of_iso (lTopHomIso M Z) (lTopHomIso X Z) (LTopStrict.eHomWhiskerRight_hom hi Z)
      (SplitUniverseQuillen.fibration_ulift.{u + 1, u + 2} (inverseImageCoreRestriction hi Z.val.1))
  · obtain ⟨c, hc, h₁, h₂⟩ := hpb Z.property
    have := Z.val.2
    have := kanComplex_inverseImageCore D.val.1 Z.val.1
    have := kanComplex_inverseImageCore Y.val.1 Z.val.1
    have := kanComplex_inverseImageCore X.val.1 Z.val.1
    have := kanComplex_inverseImageCore M.val.1 Z.val.1
    refine ⟨L.obj (pullback (inverseImageCoreRestriction hi Z.val.1)
        (inverseImageCoreRestriction hg Z.val.1)), L.map (pullback.fst _ _) ≫ (lTopHomIso M Z).inv,
      L.map (pullback.snd _ _) ≫ (lTopHomIso Y Z).inv, (lTopHomIso D Z).hom ≫ L.map c,
      ?_, ?_, ?_, ?_⟩
    · exact isPullback_of_isos (isPullback_uliftFunctor (.of_hasPullback _ _)) _ _ (lTopHomIso X Z)
        (LTopStrict.eHomWhiskerRight_hom hi Z) (LTopStrict.eHomWhiskerRight_hom hg Z)
    · have := hfib Z.property
      have : Fibration (pullback.snd (inverseImageCoreRestriction hi Z.val.1)
        (inverseImageCoreRestriction hg Z.val.1)) := kanFibration_pullback_snd _ _
      have : (pullback (inverseImageCoreRestriction hi Z.val.1)
        (inverseImageCoreRestriction hg Z.val.1)).KanComplex := isFibrant_of_fibration
          (pullback.snd _ _)
      exact hasSimplicialHomotopyInverse_iso_ulift (kanComplex_lTopSimplicial_hom D Z) _ hc
    · exact comp_of_isos _ _ (LTopStrict.eHomWhiskerRight_hom hk Z)
        ((L.map_comp _ _).symm.trans (congrArg L.map h₁))
    · exact comp_of_isos _ _ (LTopStrict.eHomWhiskerRight_hom hr Z)
        ((L.map_comp _ _).symm.trans (congrArg L.map h₂))

end

end HigherToposTheory
