module

public import HigherToposTheory.Chapter6.RealizationConnectivityModel
import HigherToposTheory.Chapter1.GeometricKanLifting
import HigherToposTheory.Chapter2.SimplicialFactorizations
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter4.QuillenTheoremA
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# The strict relative mapping criterion in HTT 6.5.3.10

[HTT Lemma 6.5.3.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=697) and
[HTT Corollary 6.5.1.14](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=680)
(April 9, 2017, printed pp. 679–680 and 662).

Corollary 6.5.1.14 tests `(k + 1)`-connectivity of `f : X → X'` by the maps
`Map_{/X'}(id, Y) → Map_{/X'}(f, Y)` for `k`-truncated objects `Y` over `X'`.
For spaces the strict model of `Map_{/B}(Y, A)` for a Kan fibration `p : A → B`
and a map `b : Y → B` is the fiber of `[Y, A] → [Y, B]` over `b`. This file
proves the strict model criterion for the original realization arrow of
HTT 6.5.3.10: for every Kan fibration with `(n - 1)`-truncated vertex fibers,
precomposition with `|q|` is a geometric weak equivalence of these strict
relative mapping objects. On the row-monic representative it is a trivial Kan
fibration.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory.RealizationConnectivity

noncomputable section

local instance realizationCriterionKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

local instance realizationCriterionTwoOutOfThree :
    simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

local instance realizationCriterionIdentities :
    simplicialGeometricWeakEquivalences.{u}.ContainsIdentities := by
  rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
  infer_instance

/-! ### Strict relative mapping objects -/

/-- The internal hom `[Y, -]`, written through Mathlib's `internalHom` bifunctor so that
it matches `internalHom.PullbackObjObj` literally. -/
abbrev homObj (Y : SSet.{u}) : SSet.{u} ⥤ SSet.{u} := internalHom.obj (op Y)

/-- Restriction `[Y, -] → [X, -]` along `w : X → Y`. -/
abbrev homPre {X Y : SSet.{u}} (w : X ⟶ Y) : homObj Y ⟶ homObj X := internalHom.map w.op

/-- The global point of `[Y, B]` classifying `b : Y → B`. -/
def homPoint {Y B : SSet.{u}} (b : Y ⟶ B) : 𝟙_ SSet.{u} ⟶ (homObj Y).obj B :=
  curry ((ρ_ Y).hom ≫ b)

theorem homPoint_pre {X Y B : SSet.{u}} (w : X ⟶ Y) (b : Y ⟶ B) :
    homPoint b ≫ (homPre w).app B = homPoint (w ≫ b) := by
  change curry ((ρ_ Y).hom ≫ b) ≫ (pre w).app B = curry ((ρ_ X).hom ≫ w ≫ b)
  rw [curry_pre_app, ← Category.assoc, rightUnitor_naturality, Category.assoc]

/-- The strict mapping object `Map_{/B}(Y, A)` of maps `Y → A` over `b : Y → B`,
for `p : A → B`: the fiber of `[Y, A] → [Y, B]` over `b`. -/
abbrev sliceHom {A B : SSet.{u}} (p : A ⟶ B) {Y : SSet.{u}} (b : Y ⟶ B) : SSet.{u} :=
  pullback ((homObj Y).map p) (homPoint b)

/-- Precomposition with `w : X → Y` on strict relative mapping objects. -/
def slicePrecomp {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (b' : X ⟶ B) (hb : w ≫ b = b') : sliceHom p b ⟶ sliceHom p b' :=
  pullback.map _ _ _ _ ((homPre w).app A) (𝟙 _) ((homPre w).app B)
    ((homPre w).naturality p).symm (by rw [Category.id_comp, homPoint_pre, hb])

@[reassoc (attr := simp)]
theorem slicePrecomp_fst {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (b' : X ⟶ B) (hb : w ≫ b = b') :
    slicePrecomp p w b b' hb ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (homPre w).app A :=
  pullback.lift_fst _ _ _

private theorem toUnit_ext {Z : SSet.{u}} (f g : Z ⟶ 𝟙_ SSet.{u}) : f = g :=
  Subsingleton.elim (α := Z ⟶ 𝟙_ SSet.{u}) f g

theorem slicePrecomp_comp {A B : SSet.{u}} (p : A ⟶ B) {X Y Z : SSet.{u}} (v : X ⟶ Y)
    (w : Y ⟶ Z) (b : Z ⟶ B) (b' : Y ⟶ B) (b'' : X ⟶ B) (hb : w ≫ b = b')
    (hb' : v ≫ b' = b'') :
    slicePrecomp p w b b' hb ≫ slicePrecomp p v b' b'' hb' =
      slicePrecomp p (v ≫ w) b b'' (by rw [Category.assoc, hb, hb']) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, slicePrecomp_fst, slicePrecomp_fst_assoc, homPre, op_comp,
      Functor.map_comp, NatTrans.comp_app]
  · exact toUnit_ext _ _

theorem slicePrecomp_id {A B : SSet.{u}} (p : A ⟶ B) {Y : SSet.{u}} (b : Y ⟶ B) :
    slicePrecomp p (𝟙 Y) b b (Category.id_comp b) = 𝟙 _ := by
  apply pullback.hom_ext
  · simp only [slicePrecomp_fst, homPre, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app,
      Category.comp_id, Category.id_comp]
  · exact toUnit_ext _ _

private theorem leibnizLift_eq {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) :
    pullback.fst ((homObj X).map p) (homPoint (w ≫ b)) ≫ (homObj X).map p =
      (pullback.snd ((homObj X).map p) (homPoint (w ≫ b)) ≫ homPoint b) ≫ (homPre w).app B := by
  rw [Category.assoc, homPoint_pre, pullback.condition]

/-- The inclusion of the strict relative mapping object of `X` over `w ≫ b` into the
target of the Leibniz pullback map. -/
def leibnizFiberInclusion {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (P : internalHom.PullbackObjObj w p) : sliceHom p (w ≫ b) ⟶ P.pt :=
  P.isPullback.lift _ _ (leibnizLift_eq p w b)

/-- The precomposition map is the base change of the Leibniz pullback map
`[Y, A] → [X, A] ×_{[X, B]} [Y, B]` along the inclusion of the fiber over `b`. -/
theorem isPullback_slicePrecomp {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}} (w : X ⟶ Y)
    (b : Y ⟶ B) (P : internalHom.PullbackObjObj w p) :
    IsPullback (pullback.fst _ _) (slicePrecomp p w b (w ≫ b) rfl) P.π
      (leibnizFiberInclusion p w b P) := by
  let ℓ := leibnizFiberInclusion p w b P
  have hℓfst : ℓ ≫ P.fst = pullback.fst _ _ := P.isPullback.lift_fst _ _ _
  have hℓsnd : ℓ ≫ P.snd = pullback.snd _ _ ≫ homPoint b := P.isPullback.lift_snd _ _ _
  have hbot : IsPullback ℓ (pullback.snd ((homObj X).map p) (homPoint (w ≫ b))) P.snd
      (homPoint b) := by
    refine IsPullback.of_right (h₁₂ := P.fst) (h₂₂ := (homPre w).app B)
      (v₁₃ := (homObj X).map p) ?_ hℓsnd P.isPullback
    rw [hℓfst, homPoint_pre]
    exact IsPullback.of_hasPullback _ _
  refine IsPullback.of_bot (v₂₁ := pullback.snd ((homObj X).map p) (homPoint (w ≫ b)))
    (v₂₂ := P.snd) ?_ ?_ hbot
  · rw [toUnit_ext (slicePrecomp p w b (w ≫ b) rfl ≫ pullback.snd _ _) (pullback.snd _ _),
      P.π_snd]
    exact IsPullback.of_hasPullback _ _
  · apply P.isPullback.hom_ext
    · rw [Category.assoc, Category.assoc, P.π_fst, hℓfst, slicePrecomp_fst]
    · rw [Category.assoc, Category.assoc, P.π_snd, hℓsnd, ← Category.assoc,
        toUnit_ext (slicePrecomp p w b (w ≫ b) rfl ≫ pullback.snd _ _) (pullback.snd _ _),
        ← pullback.condition]

/-- If the Leibniz pullback map is a trivial Kan fibration, so is precomposition on
each strict relative mapping object. -/
theorem slicePrecomp_rlp_of_pullbackObjObj {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}}
    (w : X ⟶ Y) (b : Y ⟶ B) (P : internalHom.PullbackObjObj w p)
    (hP : (monomorphisms SSet.{u}).rlp P.π) (b' : X ⟶ B) (hb : w ≫ b = b') :
    (monomorphisms SSet.{u}).rlp (slicePrecomp p w b b' hb) := by
  subst hb
  exact MorphismProperty.of_isPullback (isPullback_slicePrecomp p w b P) hP

/-- An anodyne map has trivially fibrant Leibniz pullback maps into every Kan fibration. -/
theorem pullbackObjObj_rlp_of_anodyne {A B X Y : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (w : X ⟶ Y) (hw : anodyneExtensions w) (P : internalHom.PullbackObjObj w p) :
    (monomorphisms SSet.{u}).rlp P.π := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  let Q := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) w (boundary.{u} m).ι
  apply (internalHomAdjunction₂.hasLiftingProperty_iff Q P).1
  exact anodyneExtensions_pushoutObjObjι' Q hw p
    ((SSet.modelCategoryQuillen.fibration_iff p).1 (by infer_instance))

/-- Precomposition with an anodyne map is a trivial Kan fibration of strict relative
mapping objects into a Kan fibration. -/
theorem slicePrecomp_rlp_of_anodyne {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    {X Y : SSet.{u}} (w : X ⟶ Y) (hw : anodyneExtensions w) (b : Y ⟶ B) (b' : X ⟶ B)
    (hb : w ≫ b = b') : (monomorphisms SSet.{u}).rlp (slicePrecomp p w b b' hb) :=
  slicePrecomp_rlp_of_pullbackObjObj p w b _
    (pullbackObjObj_rlp_of_anodyne p w hw (Functor.PullbackObjObj.ofHasPullback _ w p)) b' hb

private theorem weak_of_rlp {X Y : SSet.{u}} {f : X ⟶ Y} (hf : (monomorphisms SSet.{u}).rlp f) :
    simplicialGeometricWeakEquivalences f :=
  simplicialGeometricWeakEquivalences_of_trivialKanFibrations
    (by rwa [trivialKanFibrations_eq_rlp_monomorphisms])

/-- Brown's argument: precomposition with any geometric weak equivalence is a geometric
weak equivalence of strict relative mapping objects into a Kan fibration. -/
theorem slicePrecomp_weak {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    {X Y : SSet.{u}} (w : X ⟶ Y) (hw : simplicialGeometricWeakEquivalences w) (b : Y ⟶ B)
    (b' : X ⟶ B) (hb : w ≫ b = b') :
    simplicialGeometricWeakEquivalences (slicePrecomp p w b b' hb) := by
  let h := MorphismProperty.factorizationData (monomorphisms SSet.{u}) trivialKanFibrations w
  let : Mono h.i := h.hi
  have htW : simplicialGeometricWeakEquivalences h.p :=
    simplicialGeometricWeakEquivalences_of_trivialKanFibrations h.hp
  have hiW : simplicialGeometricWeakEquivalences h.i :=
    MorphismProperty.of_postcomp _ _ h.p htW (by rw [h.fac]; exact hw)
  -- A section of the trivial fibration.
  have hsec : HasLiftingProperty (initial.to Y) h.p := by
    have : Mono (initial.to Y) := (initialIsInitial.mono_from _)
    have hp : (monomorphisms SSet.{u}).rlp h.p := trivialKanFibrations_eq_rlp_monomorphisms.le _ h.hp
    exact hp _ (monomorphisms.infer_property _)
  let sq : CommSq (initial.to h.Z) (initial.to Y) h.p (𝟙 Y) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s := sq.lift
  have hs : s ≫ h.p = 𝟙 Y := sq.fac_right
  let : Mono s := mono_of_mono_fac hs
  have hsW : simplicialGeometricWeakEquivalences s :=
    MorphismProperty.of_postcomp _ _ h.p htW (by
      rw [hs]; exact MorphismProperty.id_mem _ _)
  have hsA : anodyneExtensions s :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences s).2 ⟨inferInstance, hsW⟩
  have hiA : anodyneExtensions h.i :=
    (anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences h.i).2 ⟨inferInstance, hiW⟩
  -- Precomposition with the trivial fibration has the section as weak retraction.
  have hT : simplicialGeometricWeakEquivalences (slicePrecomp p h.p b (h.p ≫ b) rfl) := by
    have hcomp : slicePrecomp p h.p b (h.p ≫ b) rfl ≫
        slicePrecomp p s (h.p ≫ b) b (by rw [← Category.assoc, hs, Category.id_comp]) = 𝟙 _ := by
      rw [slicePrecomp_comp]
      simp only [hs]
      exact slicePrecomp_id p b
    exact MorphismProperty.of_postcomp _ _ _
      (weak_of_rlp (slicePrecomp_rlp_of_anodyne p s hsA _ _ _))
      (by rw [hcomp]; exact MorphismProperty.id_mem _ _)
  have hfac : slicePrecomp p h.p b (h.p ≫ b) rfl ≫
      slicePrecomp p h.i (h.p ≫ b) b' (by rw [← Category.assoc, h.fac, hb]) =
        slicePrecomp p w b b' hb := by
    rw [slicePrecomp_comp]
    simp only [h.fac]
  rw [← hfac]
  exact MorphismProperty.comp_mem _ _ _ hT
    (weak_of_rlp (slicePrecomp_rlp_of_anodyne p h.i hiA _ _ _))

/-! ### The original realization arrow -/

/-- **The strict relative mapping criterion of HTT 6.5.3.10.** For an original
transformation `q` of simplicial diagrams of simplicial sets whose components are
weak equivalences in degrees `≤ n`, and every Kan fibration `p : A → B` whose actual
vertex fibers are `(n - 1)`-truncated, precomposition with the realization arrow
`|q| : |F| → |G|` is a geometric weak equivalence
`Map_{/B}(|G|, A) → Map_{/B}(|F|, A)` over every `b : |G| → B`. This is the strict
model of the mapping test in HTT Corollary 6.5.1.14. -/
theorem realization_slicePrecomp_weak {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    {A B : SSet.{u}} (p : A ⟶ B) [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ B, IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v))
    (b : realization G ⟶ B) :
    simplicialGeometricWeakEquivalences
      (slicePrecomp p (realizationMap q) b (realizationMap q ≫ b) rfl) := by
  obtain ⟨T, i, j, _, hfac, hj, hi⟩ := exists_realization_orthogonal_representative q n h
  have hI : (monomorphisms SSet.{u}).rlp
      (slicePrecomp p (realizationMap i) (realizationMap j ≫ b) (realizationMap q ≫ b)
        (by rw [← Category.assoc, hfac])) :=
    slicePrecomp_rlp_of_pullbackObjObj p _ _ _
      (hi p hp (Functor.PullbackObjObj.ofHasPullback _ _ p)) _ _
  have hcomp := slicePrecomp_comp p (realizationMap i) (realizationMap j) b
    (realizationMap j ≫ b) (realizationMap q ≫ b) rfl (by rw [← Category.assoc, hfac])
  have hq : slicePrecomp p (realizationMap i ≫ realizationMap j) b (realizationMap q ≫ b)
      (by rw [Category.assoc]; rw [← Category.assoc, hfac]) =
        slicePrecomp p (realizationMap q) b (realizationMap q ≫ b) rfl := by
    simp only [hfac]
  rw [← hq, ← hcomp]
  exact MorphismProperty.comp_mem _ _ _ (slicePrecomp_weak p _ hj _ _ _) (weak_of_rlp hI)

private theorem slicePrecomp_congr {A B : SSet.{u}} (p : A ⟶ B) {X Y : SSet.{u}}
    {w w' : X ⟶ Y} (hw : w = w') (b : Y ⟶ B) (b₁ b₂ : X ⟶ B) (hb₁ : w ≫ b = b₁)
    (hb₂ : w' ≫ b = b₂) :
    slicePrecomp p w b b₁ hb₁ =
      slicePrecomp p w' b b₂ hb₂ ≫ eqToHom (by rw [← hb₁, ← hb₂, hw]) := by
  subst hw hb₁ hb₂
  simp

/-- **The criterion on any Kan replacement of the realization arrow.** Let
`rF : |F| → X'` and `rG : |G| → Y'` be geometric weak equivalences and `f' : X' → Y'`
a map with `rF ≫ f' = |q| ≫ rG`, for instance fibrant replacements presenting the
arrow in the ∞-category of spaces. Then for every Kan fibration `p : A → Y'` with
`(n - 1)`-truncated vertex fibers, precomposition with `f'` is a geometric weak
equivalence `Map_{/Y'}(Y', A) → Map_{/Y'}(X', A)`. This is the strict model of the
map `Map_{/Y'}(id, Y) → Map_{/Y'}(f', Y)` of HTT Corollary 6.5.1.14. -/
theorem replacement_slicePrecomp_weak {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌)))
    {X' Y' : SSet.{u}} (rF : realization F ⟶ X') (rG : realization G ⟶ Y') (f' : X' ⟶ Y')
    (hrF : simplicialGeometricWeakEquivalences rF)
    (hrG : simplicialGeometricWeakEquivalences rG)
    (hsq : rF ≫ f' = realizationMap q ≫ rG)
    {A : SSet.{u}} (p : A ⟶ Y') [Fibration p]
    (hp : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y', IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) :
    simplicialGeometricWeakEquivalences (slicePrecomp p f' (𝟙 Y') f' (Category.comp_id f')) := by
  have h₁ := slicePrecomp_comp p rF f' (𝟙 Y') f' (rF ≫ f') (Category.comp_id f') rfl
  have h₂ := slicePrecomp_comp p (realizationMap q) rG (𝟙 Y') rG (realizationMap q ≫ rG)
    (Category.comp_id rG) rfl
  have h₃ : slicePrecomp p (rF ≫ f') (𝟙 Y') (rF ≫ f') (by rw [Category.comp_id]) =
      slicePrecomp p (realizationMap q ≫ rG) (𝟙 Y') (realizationMap q ≫ rG)
        (by rw [Category.comp_id]) ≫ eqToHom (by rw [hsq]) := by
    exact slicePrecomp_congr p hsq _ _ _ _ _
  have hRHS : simplicialGeometricWeakEquivalences
      (slicePrecomp p f' (𝟙 Y') f' (Category.comp_id f') ≫
        slicePrecomp p rF f' (rF ≫ f') rfl) := by
    rw [h₁, h₃, ← h₂]
    refine MorphismProperty.comp_mem _ _ _ (MorphismProperty.comp_mem _ _ _
      (slicePrecomp_weak p rG hrG _ _ _) (realization_slicePrecomp_weak q n h p hp rG)) ?_
    exact MorphismProperty.of_isIso _ _
  exact MorphismProperty.of_postcomp _ _ _ (slicePrecomp_weak p rF hrF _ _ _) hRHS

/-- On the row-monic representative, the strict relative mapping criterion holds
with a trivial Kan fibration. The representative has the same source and an actual
geometric weak equivalence back to the given target. -/
theorem exists_realization_slicePrecomp_trivial {F G : Diagram.{u}} (q : F ⟶ G) (n : ℕ)
    (h : ∀ d : ℕ, d ≤ n → simplicialGeometricWeakEquivalences (q.app (op ⦋d⦌))) :
    ∃ (T : Diagram.{u}) (i : F ⟶ T) (j : T ⟶ G),
      (∀ d, Mono (i.app d)) ∧
      realizationMap i ≫ realizationMap j = realizationMap q ∧
      simplicialGeometricWeakEquivalences (realizationMap j) ∧
      ∀ {A B : SSet.{u}} (p : A ⟶ B) [Fibration p],
        (∀ v : (Δ[0] : SSet.{u}) ⟶ B,
          IsHomotopyTruncated ((n : ℤ) - 1) (pullback p v)) →
        ∀ b : realization T ⟶ B,
          (monomorphisms SSet.{u}).rlp
            (slicePrecomp p (realizationMap i) b (realizationMap i ≫ b) rfl) := by
  obtain ⟨T, i, j, hm, hfac, hj, hi⟩ := exists_realization_orthogonal_representative q n h
  exact ⟨T, i, j, hm, hfac, hj, fun p _ hp b ↦ slicePrecomp_rlp_of_pullbackObjObj p _ b _
    (hi p hp (Functor.PullbackObjObj.ofHasPullback _ _ p)) _ rfl⟩

end

end HigherToposTheory.RealizationConnectivity
