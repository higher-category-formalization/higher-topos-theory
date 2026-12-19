module

public import HigherToposTheory.Chapter1.GeometricKanComparison
public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import LeanFormalizations.Quasicategories.EnrichedWalkingArrowAttachment

import HigherToposTheory.Chapter1.SimplicialGeometricEnrichment
import all LeanFormalizations.Quasicategories.EnrichedHomWordBoundary
import LeanFormalizations.Quasicategories.KanPushoutGluing
import LeanFormalizations.Quasicategories.KanSequentialGluing

/-!
# Comparing enriched Hom words

The word spaces and their attaching boundaries in the proof of
[HTT Proposition A.3.2.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=878)
are compared by applying the enriched functor to the old Hom factors and
leaving the new slots fixed.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedHomWordComparison

open LeanFormalizations.Quasicategories
open EnrichedHomWordBoundary RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

private structure SubcomplexComparison {X X' : SSet.{u}} (A : X.Subcomplex) (A' : X'.Subcomplex) where
  ambient : X ⟶ X'
  boundary : (A : SSet.{u}) ⟶ (A' : SSet.{u})
  comm : A.ι ≫ ambient = boundary ≫ A'.ι

private def SubcomplexComparison.identity {X : SSet.{u}} (A : X.Subcomplex) :
    SubcomplexComparison A A where
  ambient := 𝟙 _
  boundary := 𝟙 _
  comm := by simp

private def SubcomplexComparison.top {X X' : SSet.{u}} (f : X ⟶ X') :
    SubcomplexComparison (⊤ : X.Subcomplex) (⊤ : X'.Subcomplex) where
  ambient := f
  boundary := (Subcomplex.topIso X).hom ≫ f ≫ (Subcomplex.topIso X').inv
  comm := by
    change (Subcomplex.topIso X).hom ≫ f =
      ((Subcomplex.topIso X).hom ≫ f ≫ (Subcomplex.topIso X').inv) ≫ (Subcomplex.topIso X').hom
    simp

private theorem SubcomplexComparison.top_boundary_isGeometric {X X' : SSet.{u}}
    (f : X ⟶ X') (hf : simplicialGeometricWeakEquivalences f) :
    simplicialGeometricWeakEquivalences (SubcomplexComparison.top f).boundary :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hf
      (simplicialGeometricWeakEquivalences.of_isIso _))

private theorem prodIso_hom_ι {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    (A.prodIso B).hom ≫ (A.ι ⊗ₘ B.ι) = (A.prod B).ι := by
  have h : (A.prodIso B).inv ≫ (A.prod B).ι = A.ι ⊗ₘ B.ι := rfl
  exact ((A.prodIso B).inv_comp_eq.mp h).symm

private def SubcomplexComparison.prod {X X' Y Y' : SSet.{u}}
    {A : X.Subcomplex} {A' : X'.Subcomplex} {B : Y.Subcomplex} {B' : Y'.Subcomplex}
    (a : SubcomplexComparison A A') (b : SubcomplexComparison B B') :
    SubcomplexComparison (A.prod B) (A'.prod B') where
  ambient := a.ambient ⊗ₘ b.ambient
  boundary := (A.prodIso B).hom ≫ (a.boundary ⊗ₘ b.boundary) ≫ (A'.prodIso B').inv
  comm := by
    have h : (A'.prodIso B').inv ≫ (A'.prod B').ι = A'.ι ⊗ₘ B'.ι := rfl
    rw [Category.assoc, Category.assoc, h, tensorHom_comp_tensorHom,
      ← a.comm, ← b.comm, ← tensorHom_comp_tensorHom, ← Category.assoc, prodIso_hom_ι]

private theorem SubcomplexComparison.prod_boundary_isGeometric {X X' Y Y' : SSet.{u}}
    {A : X.Subcomplex} {A' : X'.Subcomplex} {B : Y.Subcomplex} {B' : Y'.Subcomplex}
    (a : SubcomplexComparison A A') (b : SubcomplexComparison B B')
    (ha : simplicialGeometricWeakEquivalences a.boundary)
    (hb : simplicialGeometricWeakEquivalences b.boundary) :
    simplicialGeometricWeakEquivalences (a.prod b).boundary :=
  simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      (simplicialGeometricWeakEquivalences_tensor _ _ ha hb)
      (simplicialGeometricWeakEquivalences.of_isIso _))

private def SubcomplexComparison.unionProd {X X' Y Y' : SSet.{u}}
    {A : X.Subcomplex} {A' : X'.Subcomplex} {B : Y.Subcomplex} {B' : Y'.Subcomplex}
    (a : SubcomplexComparison A A') (b : SubcomplexComparison B B') :
    SubcomplexComparison (A.unionProd B) (A'.unionProd B') := by
  let P := Subcomplex.unionProd.isPushout A B
  have ha : (A.ι ▷ (B : SSet.{u})) ≫ (a.ambient ⊗ₘ b.boundary) =
      (a.boundary ⊗ₘ b.boundary) ≫ (A'.ι ▷ (B' : SSet.{u})) := by
    change (A.ι ⊗ₘ 𝟙 _) ≫ (a.ambient ⊗ₘ b.boundary) = _
    rw [show (A'.ι ▷ (B' : SSet.{u})) = A'.ι ⊗ₘ 𝟙 _ by simp,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, a.comm]
  have hb : ((A : SSet.{u}) ◁ B.ι) ≫ (a.boundary ⊗ₘ b.ambient) =
      (a.boundary ⊗ₘ b.boundary) ≫ ((A' : SSet.{u}) ◁ B'.ι) := by
    change (𝟙 _ ⊗ₘ B.ι) ≫ (a.boundary ⊗ₘ b.ambient) = _
    rw [show ((A' : SSet.{u}) ◁ B'.ι) = 𝟙 _ ⊗ₘ B'.ι by simp,
      tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, b.comm]
  let boundary := P.desc ((a.ambient ⊗ₘ b.boundary) ≫ Subcomplex.unionProd.ι₁ A' B')
    ((a.boundary ⊗ₘ b.ambient) ≫ Subcomplex.unionProd.ι₂ A' B') (by
      rw [← Category.assoc, ha, Category.assoc, (Subcomplex.unionProd.isPushout A' B').w,
        ← Category.assoc, ← hb, Category.assoc])
  refine ⟨a.ambient ⊗ₘ b.ambient, boundary, P.hom_ext ?_ ?_⟩
  · simp only [boundary, Category.assoc, Subcomplex.unionProd.ι₁_ι_assoc, IsPushout.inl_desc_assoc,
      Subcomplex.unionProd.ι₁_ι]
    change (𝟙 _ ⊗ₘ B.ι) ≫ (a.ambient ⊗ₘ b.ambient) =
      (a.ambient ⊗ₘ b.boundary) ≫ (𝟙 _ ⊗ₘ B'.ι)
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, b.comm]
  · simp only [boundary, Category.assoc, Subcomplex.unionProd.ι₂_ι_assoc, IsPushout.inr_desc_assoc,
      Subcomplex.unionProd.ι₂_ι]
    change (A.ι ⊗ₘ 𝟙 _) ≫ (a.ambient ⊗ₘ b.ambient) =
      (a.boundary ⊗ₘ b.ambient) ≫ (A'.ι ⊗ₘ 𝟙 _)
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, a.comm]

private theorem mono_subcomplex_whisker {X : SSet.{u}} (A : X.Subcomplex) (Y : SSet.{u}) :
    Mono (A.ι ▷ Y) := by
  rw [NatTrans.mono_iff_mono_app]
  intro d
  apply (mono_iff_injective _).2
  intro a b h
  change (a.1.val, a.2) = (b.1.val, b.2) at h
  exact Prod.ext (Subtype.val_injective (congrArg (fun p : X.obj d × Y.obj d ↦ p.1) h))
    (congrArg (fun p : X.obj d × Y.obj d ↦ p.2) h)

private theorem SubcomplexComparison.unionProd_boundary_isGeometric {X X' Y Y' : SSet.{u}}
    {A : X.Subcomplex} {A' : X'.Subcomplex} {B : Y.Subcomplex} {B' : Y'.Subcomplex}
    (a : SubcomplexComparison A A') (b : SubcomplexComparison B B')
    (ha : simplicialGeometricWeakEquivalences a.ambient)
    (ha' : simplicialGeometricWeakEquivalences a.boundary)
    (hb : simplicialGeometricWeakEquivalences b.ambient)
    (hb' : simplicialGeometricWeakEquivalences b.boundary) :
    simplicialGeometricWeakEquivalences (a.unionProd b).boundary := by
  let _ := mono_subcomplex_whisker A (B : SSet.{u})
  let _ := mono_subcomplex_whisker A' (B' : SSet.{u})
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  apply isIso_toKanHomotopyCategory_map_of_isPushout
    (Subcomplex.unionProd.isPushout A B) (Subcomplex.unionProd.isPushout A' B')
    (a.boundary ⊗ₘ b.boundary) (a.ambient ⊗ₘ b.boundary) (a.boundary ⊗ₘ b.ambient)
    (a.unionProd b).boundary
  · change (A.ι ⊗ₘ 𝟙 _) ≫ (a.ambient ⊗ₘ b.boundary) =
      (a.boundary ⊗ₘ b.boundary) ≫ (A'.ι ⊗ₘ 𝟙 _)
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, a.comm]
  · change (𝟙 _ ⊗ₘ B.ι) ≫ (a.boundary ⊗ₘ b.ambient) =
      (a.boundary ⊗ₘ b.boundary) ≫ (𝟙 _ ⊗ₘ B'.ι)
    simp only [tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id, b.comm]
  · simp [SubcomplexComparison.unionProd]
  · simp [SubcomplexComparison.unionProd]
  · exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_tensor _ _ ha' hb')
  · exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_tensor _ _ ha hb')
  · exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_tensor _ _ ha' hb)

private def middleComparison {B B' T : SSet.{u}} (f : B ⟶ B') (S : T.Subcomplex) (n : ℕ) :
    SubcomplexComparison (middleWordBoundary B S n) (middleWordBoundary B' S n) :=
  match n with
  | 0 => SubcomplexComparison.identity S
  | n + 1 => (middleComparison f S n).unionProd
      ((SubcomplexComparison.top f).prod (SubcomplexComparison.identity S))

private theorem middleComparison_isGeometric {B B' T : SSet.{u}} (f : B ⟶ B') (S : T.Subcomplex)
    (hf : simplicialGeometricWeakEquivalences f) (n : ℕ) :
    simplicialGeometricWeakEquivalences (middleComparison f S n).ambient ∧
      simplicialGeometricWeakEquivalences (middleComparison f S n).boundary := by
  induction n with
  | zero => exact ⟨simplicialGeometricWeakEquivalences.id_mem _,
      simplicialGeometricWeakEquivalences.id_mem _⟩
  | succ n ih =>
    have h₁ := simplicialGeometricWeakEquivalences_tensor _ _ hf
      (simplicialGeometricWeakEquivalences.id_mem T)
    have h₂ := SubcomplexComparison.prod_boundary_isGeometric (SubcomplexComparison.top f)
      (SubcomplexComparison.identity S) (SubcomplexComparison.top_boundary_isGeometric f hf)
      (simplicialGeometricWeakEquivalences.id_mem (S : SSet.{u}))
    exact ⟨simplicialGeometricWeakEquivalences_tensor _ _ ih.1 h₁,
      SubcomplexComparison.unionProd_boundary_isGeometric _ _ ih.1 ih.2 h₁ h₂⟩

private theorem middleComparison_slot {B B' T : SSet.{u}} (f : B ⟶ B') (S : T.Subcomplex)
    (n : ℕ) (i : Fin (n + 1)) :
    (middleComparison f S n).ambient ≫ middleWordSlot B' T n i = middleWordSlot B T n i := by
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih =>
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [middleWordSlot, Fin.lastCases_last]
      change ((middleComparison f S n).ambient ⊗ₘ (f ⊗ₘ 𝟙 T)) ≫
          CartesianMonoidalCategory.snd _ _ ≫ CartesianMonoidalCategory.snd _ _ = _
      simp only [CartesianMonoidalCategory.tensorHom_snd_assoc,
        CartesianMonoidalCategory.tensorHom_snd, Category.comp_id]
      rfl
    · simp only [middleWordSlot, Fin.lastCases_castSucc]
      change ((middleComparison f S n).ambient ⊗ₘ (f ⊗ₘ 𝟙 T)) ≫
          CartesianMonoidalCategory.fst _ _ ≫ middleWordSlot B' T n j = _
      simp only [CartesianMonoidalCategory.tensorHom_fst_assoc, ih]
      rfl

variable {C D : SCat.{u}} (F : C ⟶ D) (x y w z : C) {T : SSet.{u}} (S : T.Subcomplex)

private def wordComparison (n : ℕ) :
    SubcomplexComparison (enrichedWordBoundary x y w z S n)
      (enrichedWordBoundary (F.obj x) (F.obj y) (F.obj w) (F.obj z) S n) :=
  (SubcomplexComparison.top (F.map w x)).prod
    ((middleComparison (F.map y x) S n).prod (SubcomplexComparison.top (F.map y z)))

/-- Apply the enriched functor to the old Hom factors of the actual word. -/
def wordMap (n : ℕ) :
    enrichedWord x y w z T n ⟶ enrichedWord (F.obj x) (F.obj y) (F.obj w) (F.obj z) T n :=
  (wordComparison F x y w z S n).ambient

/-- The comparison of the actual subcomplexes of words with a restricted slot. -/
def wordBoundaryMap (n : ℕ) :
    (enrichedWordBoundary x y w z S n : SSet.{u}) ⟶
    (enrichedWordBoundary (F.obj x) (F.obj y) (F.obj w) (F.obj z) S n : SSet.{u}) :=
  (wordComparison F x y w z S n).boundary

@[reassoc]
theorem wordBoundaryMap_ι (n : ℕ) :
    (enrichedWordBoundary x y w z S n).ι ≫ wordMap F x y w z S n =
      wordBoundaryMap F x y w z S n ≫
        (enrichedWordBoundary (F.obj x) (F.obj y) (F.obj w) (F.obj z) S n).ι :=
  (wordComparison F x y w z S n).comm

/-- The comparison leaves each new arrow slot fixed. -/
@[reassoc]
theorem wordMap_slot (n : ℕ) (i : Fin (n + 1)) :
    wordMap F x y w z S n ≫ enrichedWordSlot (F.obj x) (F.obj y) (F.obj w) (F.obj z) T n i =
      enrichedWordSlot x y w z T n i := by
  change (F.map w x ⊗ₘ ((middleComparison (F.map y x) S n).ambient ⊗ₘ F.map y z)) ≫ _ = _
  simp only [enrichedWordSlot, CartesianMonoidalCategory.tensorHom_snd_assoc,
    CartesianMonoidalCategory.tensorHom_fst_assoc, middleComparison_slot]

/-- The two span comparisons in the positive-length successor step of HTT A.3.2.4. -/
theorem wordComparison_isGeometric (n : ℕ)
    (h₀ : simplicialGeometricWeakEquivalences (F.map w x))
    (h₁ : simplicialGeometricWeakEquivalences (F.map y x))
    (h₂ : simplicialGeometricWeakEquivalences (F.map y z)) :
    simplicialGeometricWeakEquivalences (wordMap F x y w z S n) ∧
      simplicialGeometricWeakEquivalences (wordBoundaryMap F x y w z S n) := by
  have hmid := middleComparison_isGeometric (F.map y x) S h₁ n
  exact ⟨simplicialGeometricWeakEquivalences_tensor _ _ h₀
      (simplicialGeometricWeakEquivalences_tensor _ _ hmid.1 h₂),
    SubcomplexComparison.prod_boundary_isGeometric _ _
      (SubcomplexComparison.top_boundary_isGeometric _ h₀)
      (SubcomplexComparison.prod_boundary_isGeometric _ _ hmid.2
        (SubcomplexComparison.top_boundary_isGeometric _ h₂))⟩

private def wordOfLengthMap (n : ℕ) :
    wordOfLength x y w z T n ⟶ wordOfLength (F.obj x) (F.obj y) (F.obj w) (F.obj z) T n :=
  match n with
  | 0 => F.map w z
  | n + 1 => wordMap F x y w z S n

private theorem wordOfLengthMap_append (n : ℕ) :
    (appendSlotIso x y w z T n).hom ≫ wordOfLengthMap F x y w z S (n + 1) =
      (wordOfLengthMap F x y w x S n ⊗ₘ (𝟙 T ⊗ₘ F.map y z)) ≫
        (appendSlotIso (F.obj x) (F.obj y) (F.obj w) (F.obj z) T n).hom := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨initialWord, slot, last⟩
  cases n <;> rfl

private theorem evaluate_wordOfLengthMap {E : SCat.{u}} (G : D ⟶ E)
    (k : T ⟶ (G.obj (F.obj x) ⟶[SSet.{u}] G.obj (F.obj y))) (n : ℕ) :
    evaluateEnrichedWord (F ≫ G) k w n z =
      wordOfLengthMap F x y w z S n ≫ evaluateEnrichedWord G k (F.obj w) n (F.obj z) := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    apply (cancel_epi (appendSlotIso x y w z T n).hom).1
    erw [evaluateEnrichedWord_append (F ≫ G) k w z n]
    erw [← Category.assoc, wordOfLengthMap_append, Category.assoc]
    erw [evaluateEnrichedWord_append G k (F.obj w) (F.obj z) n]
    erw [← Category.assoc, tensorHom_comp_tensorHom, ← ih x]
    congr 2

private theorem evaluate_wordQuotientSelf
    (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (n : ℕ) :
    evaluateEnrichedWord (oldEnrichedHomToWordQuotientCategory h)
      (enrichedWordQuotientGeneratorMap h) w n z = wordOfLengthToSimplicialQuotient w z h n := by
  let P := enrichedWordQuotientAttachingCocone h
  let I : enrichedWordQuotientCategory h ⟶ enrichedWordQuotientCategory h := 𝟙 _
  have hId := enrichedWordQuotientCoconeDesc_unique h P I (Category.comp_id _) (Category.comp_id _)
  have heq : HEq (I.map w z)
      ((enrichedWordQuotientCoconeDesc h P).map w z) := by
    rw [← hId]
    rfl
  have he : 𝟙 _ = evaluateEnrichedWordCoconeQuotient h P w z := eq_of_heq heq
  have hGen : enrichedWordCoconeGenerator h P = enrichedWordQuotientGeneratorMap h :=
    enrichedWordQuotientGenerator_homMap h
  have heval := wordOfLengthToSimplicialQuotient_evaluate P.inr (enrichedWordCoconeGenerator h P)
    h (enrichedWordCoconeGenerator_attaching h P) w z n
  change wordOfLengthToSimplicialQuotient w z h n ≫ evaluateEnrichedWordCoconeQuotient h P w z =
    evaluateEnrichedWord P.inr (enrichedWordCoconeGenerator h P) w n z at heval
  erw [← he, Category.comp_id, hGen] at heval
  exact heval.symm

/-- Comparison of the actual full word quotients. The target attaching map is
the original attaching map followed by the given enriched Hom map. -/
def quotientMap (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) :
    enrichedWordSimplicialQuotient w z h ⟶
      enrichedWordSimplicialQuotient (F.obj w) (F.obj z) (h ≫ F.map x y) := by
  let h' := h ≫ F.map x y
  refine evaluateEnrichedWordSimplicialQuotient (F ≫ oldEnrichedHomToWordQuotientCategory h')
    (enrichedWordQuotientGeneratorMap h') h ?_ w z
  exact (enrichedWordQuotientGeneratorMap_attaching h').trans (Category.assoc _ _ _)

private theorem quotientMap_wordOfLength
    (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (n : ℕ) :
    wordOfLengthToSimplicialQuotient w z h n ≫ quotientMap F x y w z S h =
      wordOfLengthMap F x y w z S n ≫
        wordOfLengthToSimplicialQuotient (F.obj w) (F.obj z) (h ≫ F.map x y) n := by
  let h' := h ≫ F.map x y
  rw [quotientMap]
  erw [wordOfLengthToSimplicialQuotient_evaluate,
    evaluate_wordOfLengthMap F x y w z S (oldEnrichedHomToWordQuotientCategory h')
      (enrichedWordQuotientGeneratorMap h') n,
    evaluate_wordQuotientSelf (F.obj x) (F.obj y) (F.obj w) (F.obj z) S h']
  rfl

/-- Each word representative maps by changing exactly the old Hom factors. -/
@[reassoc]
theorem quotientMap_word
    (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) (n : ℕ) :
    wordOfLengthToSimplicialQuotient w z h (n + 1) ≫ quotientMap F x y w z S h =
      wordMap F x y w z S n ≫
        wordOfLengthToSimplicialQuotient (F.obj w) (F.obj z) (h ≫ F.map x y) (n + 1) :=
  quotientMap_wordOfLength F x y w z S h (n + 1)

/-- On the length-zero piece the comparison is the original enriched Hom map. -/
@[reassoc]
theorem quotientMap_oldHom (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y)) :
    oldHomToSimplicialWordQuotient w z h ≫ quotientMap F x y w z S h =
      F.map w z ≫
        oldHomToSimplicialWordQuotient (F.obj w) (F.obj z) (h ≫ F.map x y) :=
  quotientMap_wordOfLength F x y w z S h 0

variable (h : (S : SSet.{u}) ⟶ (x ⟶[SSet.{u}] y))

private abbrev targetAttachingMap := h ≫ F.map x y

/-- The comparison restricts to each actual length stage of the filtration. -/
def stageMap (n : ℕ) :
    (enrichedWordQuotientStage w z h n : SSet.{u}) ⟶
    (enrichedWordQuotientStage (F.obj w) (F.obj z) (h ≫ F.map x y) n : SSet.{u}) :=
  Subcomplex.lift ((enrichedWordQuotientStage w z h n).ι ≫ quotientMap F x y w z S h) (by
    rintro d _ ⟨p, rfl⟩
    obtain ⟨k, hk, word, he⟩ :=
      (mem_enrichedWordQuotientStage_iff w z h n d p.val).1 p.property
    have hmap := ConcreteCategory.congr_hom
      (NatTrans.congr_app (quotientMap_wordOfLength F x y w z S h k) d) word
    change (quotientMap F x y w z S h).app d p.val ∈ _
    refine (mem_enrichedWordQuotientStage_iff _ _ _ n d _).2 ⟨k, hk,
      (wordOfLengthMap F x y w z S k).app d word, ?_⟩
    rw [← he]
    exact hmap.symm)

@[reassoc]
theorem stageMap_ι (n : ℕ) :
    stageMap F x y w z S h n ≫
      (enrichedWordQuotientStage (F.obj w) (F.obj z) (h ≫ F.map x y) n).ι =
        (enrichedWordQuotientStage w z h n).ι ≫ quotientMap F x y w z S h := by
  unfold stageMap
  exact Subcomplex.lift_ι _ _

private theorem stageMap_naturality {n m : ℕ} (f : n ⟶ m) :
    (enrichedWordFiltrationDiagram w z h).map f ≫ stageMap F x y w z S h m =
      stageMap F x y w z S h n ≫
        (enrichedWordFiltrationDiagram (F.obj w) (F.obj z) (targetAttachingMap F x y S h)).map f := by
  apply (cancel_mono (enrichedWordQuotientStage (F.obj w) (F.obj z)
    (targetAttachingMap F x y S h) m).ι).1
  erw [Category.assoc, stageMap_ι]

private theorem stageWordMap (n : ℕ) :
    enrichedWordToSuccStage w z h n ≫ stageMap F x y w z S h (n + 1) =
      wordMap F x y w z S n ≫
        enrichedWordToSuccStage (F.obj w) (F.obj z) (targetAttachingMap F x y S h) n := by
  apply (cancel_mono (enrichedWordQuotientStage (F.obj w) (F.obj z)
    (targetAttachingMap F x y S h) (n + 1)).ι).1
  rw [Category.assoc, stageMap_ι, ← Category.assoc, Category.assoc]
  exact quotientMap_word F x y w z S h n

private theorem stageBoundaryMap (n : ℕ) :
    enrichedWordBoundaryToStage w z h n ≫ stageMap F x y w z S h n =
      wordBoundaryMap F x y w z S n ≫
        enrichedWordBoundaryToStage (F.obj w) (F.obj z) (targetAttachingMap F x y S h) n := by
  let P := isPushout_enrichedWordQuotientStage_succ w z h n
  let Q := isPushout_enrichedWordQuotientStage_succ (F.obj w) (F.obj z)
    (targetAttachingMap F x y S h) n
  let i := enrichedWordQuotientStageSucc (F.obj w) (F.obj z) (targetAttachingMap F x y S h) n
  let : Mono i := inferInstanceAs (Mono (Subcomplex.homOfLE
    (monotone_enrichedWordQuotientStage (F.obj w) (F.obj z)
      (targetAttachingMap F x y S h) (Nat.le_succ n))))
  have step := stageMap_naturality F x y w z S h (homOfLE (Nat.le_succ n))
  rw [enrichedWordFiltrationDiagram_map_succ, enrichedWordFiltrationDiagram_map_succ] at step
  apply (cancel_mono i).1
  dsimp only [i]
  erw [Category.assoc, ← step, ← Category.assoc, P.w, Category.assoc,
    stageWordMap, ← Category.assoc, wordBoundaryMap_ι, Category.assoc, ← Q.w, ← Category.assoc]

private theorem stageMap_isGeometric (hF : ∀ a b, simplicialGeometricWeakEquivalences (F.map a b))
    (n : ℕ) : simplicialGeometricWeakEquivalences (stageMap F x y w z S h n) := by
  let h' := targetAttachingMap F x y S h
  induction n with
  | zero =>
    let e := oldHomIsoWordQuotientStageZero w z h
    let e' := oldHomIsoWordQuotientStageZero (F.obj w) (F.obj z) h'
    have he : e.hom ≫ stageMap F x y w z S h 0 = F.map w z ≫ e'.hom := by
      apply (cancel_mono (enrichedWordQuotientStage (F.obj w) (F.obj z) h' 0).ι).1
      rw [Category.assoc, stageMap_ι, ← Category.assoc]
      change (e.hom ≫ (enrichedWordQuotientStage w z h 0).ι) ≫ quotientMap F x y w z S h =
        (F.map w z ≫ e'.hom) ≫ (enrichedWordQuotientStage (F.obj w) (F.obj z) h' 0).ι
      rw [show e.hom ≫ (enrichedWordQuotientStage w z h 0).ι =
        oldHomToSimplicialWordQuotient w z h from oldHomIsoWordQuotientStageZero_hom_ι w z h,
        Category.assoc, show e'.hom ≫ (enrichedWordQuotientStage (F.obj w) (F.obj z) h' 0).ι =
          oldHomToSimplicialWordQuotient (F.obj w) (F.obj z) h' from
            oldHomIsoWordQuotientStageZero_hom_ι (F.obj w) (F.obj z) h',
        quotientMap_oldHom]
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    rw [← isIso_comp_left_iff (toKanHomotopyCategory.map e.hom), ← Functor.map_comp, he, Functor.map_comp]
    let _ := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 (hF w z)
    infer_instance
  | succ n ih =>
    obtain ⟨hw, hb⟩ := wordComparison_isGeometric F x y w z S n (hF w x) (hF y x) (hF y z)
    have step := stageMap_naturality F x y w z S h (homOfLE (Nat.le_succ n))
    rw [enrichedWordFiltrationDiagram_map_succ, enrichedWordFiltrationDiagram_map_succ] at step
    apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    exact isIso_toKanHomotopyCategory_map_of_isPushout
      (isPushout_enrichedWordQuotientStage_succ w z h n).flip
      (isPushout_enrichedWordQuotientStage_succ (F.obj w) (F.obj z) h' n).flip
      (wordBoundaryMap F x y w z S n) (wordMap F x y w z S n)
      (stageMap F x y w z S h n) (stageMap F x y w z S h (n + 1))
      (wordBoundaryMap_ι F x y w z S n) (stageBoundaryMap F x y w z S h n)
      (stageWordMap F x y w z S h n) step
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hb)
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hw)
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 ih)

/-- The full word-quotient comparison is a geometric weak equivalence when the
original enriched functor is a geometric weak equivalence on each Hom. -/
theorem quotientMap_isGeometric (hF : ∀ a b, simplicialGeometricWeakEquivalences (F.map a b)) :
    simplicialGeometricWeakEquivalences (quotientMap F x y w z S h) := by
  let h' := targetAttachingMap F x y S h
  let η : enrichedWordFiltrationDiagram w z h ⟶
      enrichedWordFiltrationDiagram (F.obj w) (F.obj z) h' :=
    { app := stageMap F x y w z S h
      naturality _ _ f := stageMap_naturality F x y w z S h f }
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
  exact isIso_toKanHomotopyCategory_map_of_isColimit_sequence
    (enrichedWordFiltrationIsColimit w z h) (enrichedWordFiltrationIsColimit (F.obj w) (F.obj z) h')
    η (quotientMap F x y w z S h) (fun n ↦ (stageMap_ι F x y w z S h n).symm)
    (fun n ↦ (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (stageMap_isGeometric F x y w z S h hF n))

/-- The comparison functor between the two actual enriched word attachments. -/
@[expose]
def quotientFunctor :
    enrichedWordQuotientCategory h ⟶ enrichedWordQuotientCategory (h ≫ F.map x y) where
  obj a := F.obj a
  map a b := quotientMap F x y a b S h
  map_id a := by
    let a' : C := a
    change (eId SSet.{u} a' ≫ oldHomToSimplicialWordQuotient a' a' h) ≫
        quotientMap F x y a' a' S h =
      eId SSet.{u} (F.obj a') ≫
        oldHomToSimplicialWordQuotient (F.obj a') (F.obj a') (h ≫ F.map x y)
    erw [Category.assoc, quotientMap_oldHom, ← Category.assoc, F.map_id]
  map_comp a b c := by
    let a' : C := a
    let b' : C := b
    let c' : C := c
    change enrichedWordSimplicialQuotientComp a' b' c' h ≫ quotientMap F x y a' c' S h = _
    unfold quotientMap
    exact evaluateEnrichedWordSimplicialQuotient_comp _ _ _ _ a' b' c'

/-- The functor agrees with the pushout comparison on the old enriched category. -/
theorem quotientFunctor_old :
    oldEnrichedHomToWordQuotientCategory h ≫ quotientFunctor F x y S h =
      F ≫ oldEnrichedHomToWordQuotientCategory (h ≫ F.map x y) := by
  apply EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl)
  intro a b
  change (oldHomToSimplicialWordQuotient a b h ≫ quotientMap F x y a b S h) ≫ 𝟙 _ =
    F.map a b ≫ oldHomToSimplicialWordQuotient (F.obj a) (F.obj b) (h ≫ F.map x y)
  erw [Category.comp_id, quotientMap_oldHom]

/-- The functor agrees with the pushout comparison on the new walking-arrow generator. -/
theorem quotientFunctor_generator :
    enrichedWordQuotientGeneratorMap h ≫ (quotientFunctor F x y S h).map x y =
      enrichedWordQuotientGeneratorMap (h ≫ F.map x y) := by
  change enrichedWordQuotientGeneratorMap h ≫ quotientMap F x y x y S h = _
  unfold quotientMap
  exact enrichedWordQuotientGeneratorMap_evaluate _ _ _ _

/-- An enriched walking-arrow attachment preserves local geometric equivalence
under change of the old simplicial category. -/
theorem quotientFunctor_fullyFaithful (hF : SimplicialFunctor.IsFullyFaithful F) :
    SimplicialFunctor.IsFullyFaithful (quotientFunctor F x y S h) := by
  rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory] at hF ⊢
  intro a b
  apply (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
  exact quotientMap_isGeometric F x y a b S h fun w z ↦
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 (hF w z)

/-- Adjoining the same arrow cells preserves essential surjectivity as well as
local geometric equivalence. Every object is an old object of the attachment. -/
theorem quotientFunctor_isGeometricEquivalence (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence (quotientFunctor F x y S h) := by
  obtain ⟨hff, hes⟩ := (SimplicialFunctor.isGeometricEquivalence_iff F).1 hF
  refine (SimplicialFunctor.isGeometricEquivalence_iff _).2
    ⟨quotientFunctor_fullyFaithful F x y S h hff, ?_⟩
  constructor
  intro b
  let b' : D := b
  obtain ⟨a, ⟨e⟩⟩ := hes.mem_essImage (SimplicialComponents.of b')
  let a' : enrichedWordQuotientCategory h := a
  exact ⟨SimplicialComponents.of a',
    ⟨(SimplicialComponents.componentFunctor
      (oldEnrichedHomToWordQuotientCategory (h ≫ F.map x y))).mapIso e⟩⟩

open SimplicialWalkingArrow

/-- On the actual new leg, the induced functor preserves the walking-arrow
inclusion with its two specified endpoints. -/
theorem quotientFunctor_inl :
    (enrichedWordQuotientAttachingCocone h).inl ≫ quotientFunctor F x y S h =
      (enrichedWordQuotientAttachingCocone (h ≫ F.map x y)).inl := by
  let G := enrichedWordQuotientGenerator h
  let G' := enrichedWordQuotientGenerator (h ≫ F.map x y)
  let Q := quotientFunctor F x y S h
  let hx : (G.val ≫ Q).obj (SimplicialWalkingArrow.source (K := T)) = F.obj x :=
    congrArg Q.obj G.property.1
  let hy : (G.val ≫ Q).obj (SimplicialWalkingArrow.target (K := T)) = F.obj y :=
    congrArg Q.obj G.property.2
  let K : MarkedEnrichedFunctor (A := asSCat T) SimplicialWalkingArrow.source SimplicialWalkingArrow.target
      (show enrichedWordQuotientCategory (h ≫ F.map x y) from F.obj x)
      (show enrichedWordQuotientCategory (h ≫ F.map x y) from F.obj y) :=
    ⟨G.val ≫ Q, hx, hy⟩
  change K.val = G'.val
  apply congrArg Subtype.val
  apply (markedFunctorEquiv T _ _).injective
  have hc := homMap_comp (F := G.val) (G := Q) (H := K.val) rfl
    G.property.1 G.property.2 rfl rfl hx hy
  change homMap G.val G.property.1 G.property.2 ≫
      (Q.map x y ≫ 𝟙 _) = homMap K.val hx hy at hc
  change homMap K.val hx hy = homMap G'.val G'.property.1 G'.property.2
  erw [← hc, Category.comp_id, enrichedWordQuotientGenerator_homMap h,
    enrichedWordQuotientGenerator_homMap (h ≫ F.map x y), quotientFunctor_generator]
  rfl

private theorem iso_isGeometricEquivalence {A B : SCat.{u}} (e : A ≅ B) :
    SimplicialFunctor.IsGeometricEquivalence e.hom := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
    intro a b
    have hIso := CoherentWeight.isIso_homMap_iso e (x := a) (y := b) rfl rfl
    have hMap : homMap e.hom (a := a) (b := b) rfl rfl = e.hom.map a b := Category.comp_id _
    rw [hMap] at hIso
    infer_instance
  · apply Functor.essSurj_of_surj
    intro b
    exact ⟨e.inv.obj b, congrArg (fun f : B ⟶ B ↦ f.obj b) e.inv_hom_id⟩

/-- Geometric equivalence is preserved by the actual comparison of any two
pushouts that attach the same walking arrow over the old comparison `F`. -/
theorem isGeometricEquivalence_of_attachmentComparison
    {P : PushoutCocone (walkingSimplicialArrow.map S.ι) (enrichedWordQuotientAttaching h).val}
    {Q : PushoutCocone (walkingSimplicialArrow.map S.ι)
      (enrichedWordQuotientAttaching (h ≫ F.map x y)).val}
    (hP : IsColimit P) (hQ : IsColimit Q) (G : P.pt ⟶ Q.pt)
    (hInl : P.inl ≫ G = Q.inl) (hInr : P.inr ≫ G = F ≫ Q.inr)
    (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence G := by
  let e := enrichedWordQuotientPushoutIso h hP
  let e' := enrichedWordQuotientPushoutIso (h ≫ F.map x y) hQ
  let G' := quotientFunctor F x y S h
  have w : e.hom ≫ G = G' ≫ e'.hom := by
    apply PushoutCocone.IsColimit.hom_ext (enrichedWordQuotientAttachingCoconeIsColimit h)
    · erw [← Category.assoc, enrichedWordQuotientPushoutIso_inl,
        ← Category.assoc, quotientFunctor_inl, enrichedWordQuotientPushoutIso_inl]
      exact hInl
    · erw [← Category.assoc, enrichedWordQuotientPushoutIso_inr,
        ← Category.assoc, quotientFunctor_old, Category.assoc, enrichedWordQuotientPushoutIso_inr]
      exact hInr
  have he := SimplicialFunctor.precomp_geometricEquivalence_iff e.hom G
    (iso_isGeometricEquivalence e)
  have he' := SimplicialFunctor.postcomp_geometricEquivalence_iff G' e'.hom
    (iso_isGeometricEquivalence e')
  have hequiv := (SimplicialFunctor.isGeometricEquivalence_iff _).1
    (quotientFunctor_isGeometricEquivalence F x y S h hF)
  have hcomp : SimplicialFunctor.IsFullyFaithful (G' ≫ e'.hom) ∧
      SimplicialFunctor.IsEssentiallySurjective (G' ≫ e'.hom) :=
    ⟨he'.1.2 hequiv.1, he'.2.2 hequiv.2⟩
  rw [← w] at hcomp
  exact (SimplicialFunctor.isGeometricEquivalence_iff G).2 ⟨he.1.1 hcomp.1, he.2.1 hcomp.2⟩

/-- Pushing out a geometric equivalence along a single enriched walking-arrow
attachment preserves geometric equivalence. The result uses the actual two
pushout squares and an arbitrary attaching functor. -/
theorem isGeometricEquivalence_of_walkingArrowCobaseChange
    {C' D' : SCat.{u}} (p : asSCat (S : SSet.{u}) ⟶ C) {j : asSCat T ⟶ C'}
    {i : C ⟶ C'} {F : C ⟶ D} {G : C' ⟶ D'} {i' : D ⟶ D'}
    (hAttach : IsPushout (walkingSimplicialArrow.map S.ι) p j i)
    (hChange : IsPushout i F G i') (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence G := by
  let a := p.obj (SimplicialWalkingArrow.source (K := (S : SSet.{u})))
  let b := p.obj (SimplicialWalkingArrow.target (K := (S : SSet.{u})))
  let old : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u}))
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target a b := ⟨p, rfl, rfl⟩
  let k := markedFunctorEquiv (S : SSet.{u}) a b old
  let new : MarkedEnrichedFunctor (A := asSCat (S : SSet.{u}))
      SimplicialWalkingArrow.source SimplicialWalkingArrow.target (F.obj a) (F.obj b) :=
    ⟨p ≫ F, rfl, rfl⟩
  have e : (enrichedWordQuotientAttaching k).val = p :=
    congrArg Subtype.val ((markedFunctorEquiv (S : SSet.{u}) a b).symm_apply_apply old)
  have hk : markedFunctorEquiv (S : SSet.{u}) (F.obj a) (F.obj b) new = k ≫ F.map a b := by
    have hc := homMap_comp (F := p) (G := F) (H := p ≫ F)
      (a := SimplicialWalkingArrow.source) (b := SimplicialWalkingArrow.target)
      (c := a) (d := b) (s := F.obj a) (t := F.obj b) rfl rfl rfl rfl rfl rfl rfl
    change k ≫ (F.map a b ≫ 𝟙 _) =
      markedFunctorEquiv (S : SSet.{u}) (F.obj a) (F.obj b) new at hc
    erw [Category.comp_id] at hc
    exact hc.symm
  have e' : (enrichedWordQuotientAttaching (k ≫ F.map a b)).val = p ≫ F := by
    change ((markedFunctorEquiv (S : SSet.{u}) (F.obj a) (F.obj b)).symm
      (k ≫ F.map a b)).val = _
    rw [← hk, Equiv.symm_apply_apply]
  have H : IsPushout (walkingSimplicialArrow.map S.ι)
      (enrichedWordQuotientAttaching k).val j i := by simpa only [e] using hAttach
  have H' : IsPushout (walkingSimplicialArrow.map S.ι)
      (enrichedWordQuotientAttaching (k ≫ F.map a b)).val (j ≫ G) i' := by
    erw [e']
    exact hAttach.paste_vert hChange
  exact isGeometricEquivalence_of_attachmentComparison F a b S k
    H.isColimit H'.isColimit G rfl hChange.w hF

end

end HigherToposTheory.EnrichedHomWordComparison
