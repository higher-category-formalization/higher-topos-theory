module

public import HigherToposTheory.Chapter1.GeometricEnrichedComparison
public import HigherToposTheory.Chapter1.CoherentRealization
import all HigherToposTheory.Chapter1.CoherentRealization
import HigherToposTheory.Chapter1.SimplicialCategoryCoproducts
import HigherToposTheory.Chapter1.SimplicialCategoryFilteredColimits
import HigherToposTheory.Chapter1.FinitePartialCellAttachments
import all HigherToposTheory.Chapter3.EnrichedHomWordComparison
import HigherToposTheory.Chapter5.CoherentBoundaryAttachment
import LeanFormalizations.CompleteSegalSpaces.Reedy
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Types.Pushouts

/-!
# Cobase change along realized simplicial monomorphisms

The simplicial-category case of the cell argument in [HTT Proposition
A.3.2.4, pp. 858–861](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=876).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.CoherentRealizationCobaseChange

noncomputable section

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

private abbrev GeometricEquivalence := @SimplicialFunctor.IsGeometricEquivalence.{u}

private def PreservesGeometricEquivalences {A B : SCat.{u}} (k : A ⟶ B) : Prop :=
  ∀ ⦃C C' D D' : SCat.{u}⦄ {p : A ⟶ C} {j : B ⟶ C'} {i : C ⟶ C'}
    {F : C ⟶ D} {G : C' ⟶ D'} {i' : D ⟶ D'},
    IsPushout k p j i → IsPushout i F G i' → GeometricEquivalence F → GeometricEquivalence G

private theorem comparison_of_iso {A B C D : SCat.{u}} (e : A ≅ B) (e' : C ≅ D)
    (F : A ⟶ C) (G : B ⟶ D) (w : e.hom ≫ G = F ≫ e'.hom)
    (hF : GeometricEquivalence F) : GeometricEquivalence G := by
  have h₁ := SimplicialFunctor.precomp_geometricEquivalence_iff e.hom G
    (EnrichedHomWordComparison.iso_isGeometricEquivalence e)
  have h₂ := SimplicialFunctor.postcomp_geometricEquivalence_iff F e'.hom
    (EnrichedHomWordComparison.iso_isGeometricEquivalence e')
  obtain ⟨hFull, hEss⟩ := (SimplicialFunctor.isGeometricEquivalence_iff F).1 hF
  have h : SimplicialFunctor.IsFullyFaithful (F ≫ e'.hom) ∧
      SimplicialFunctor.IsEssentiallySurjective (F ≫ e'.hom) :=
    ⟨h₂.1.2 hFull, h₂.2.2 hEss⟩
  rw [← w] at h
  exact (SimplicialFunctor.isGeometricEquivalence_iff G).2 ⟨h₁.1.1 h.1, h₁.2.1 h.2⟩

private theorem PreservesGeometricEquivalences.of_isPushout {A B C D : SCat.{u}}
    {k : A ⟶ B} {p : A ⟶ C} {j : B ⟶ D} {i : C ⟶ D}
    (h : PreservesGeometricEquivalences k) (q : IsPushout k p j i) :
    PreservesGeometricEquivalences i := by
  intro _ _ _ _ _ _ _ _ _ _ q' change' hF
  exact h (q.paste_vert q') change' hF

private theorem preservesGeometricEquivalences_of_isIso {A B : SCat.{u}} (k : A ⟶ B)
    [IsIso k] : PreservesGeometricEquivalences k := by
  intro _ _ _ _ _ _ i F G i' hAttach hChange hF
  let := hAttach.isIso_inr_of_isIso
  let := hChange.isIso_inr_of_isIso
  exact comparison_of_iso (asIso i) (asIso i') F G hChange.w hF

private theorem PreservesGeometricEquivalences.comp {A B T : SCat.{u}}
    {f : A ⟶ B} {g : B ⟶ T} (hf : PreservesGeometricEquivalences f)
    (hg : PreservesGeometricEquivalences g) : PreservesGeometricEquivalences (f ≫ g) := by
  intro C C' D D' p j i F G i' hAttach hChange hF
  let left := IsPushout.of_hasPushout f p
  let r : pushout f p ⟶ C' := left.desc (g ≫ j) i (by rw [← Category.assoc, hAttach.w])
  have hr : IsPushout g (pushout.inl f p) j r := hAttach.of_left' left
  have hcomp : pushout.inr f p ≫ r = i := left.inr_desc _ _ _
  let lowerLeft := IsPushout.of_hasPushout (pushout.inr f p) F
  have hOuter : IsPushout (pushout.inr f p ≫ r) F G i' := hcomp.symm ▸ hChange
  exact hg hr (hOuter.of_left' lowerLeft) (hf left lowerLeft hF)

private abbrev pair (C T : SCat.{u}) (j : Option PUnit.{u + 1}) : SCat.{u} :=
  match j with
  | none => C
  | some _ => T

private abbrev pairMap {C D T : SCat.{u}} (F : C ⟶ D) (j : Option PUnit.{u + 1}) :
    pair C T j ⟶ pair D T j :=
  match j with
  | none => F
  | some _ => 𝟙 _

open SimplicialCategoryCoproduct

private theorem isPushout_of_initial {I T C : SCat.{u}} (init : IsInitial I)
    (u₀ : I ⟶ T) (p : I ⟶ C) :
    IsPushout u₀ p (ι (pair C T) (some PUnit.unit)) (ι (pair C T) none) := by
  refine IsPushout.mk' (init.hom_ext _ _) (fun _ _ _ h₁ h₂ ↦ ?_) (fun Z a b _ ↦ ?_)
  · apply SimplicialCategoryCoproduct.hom_ext (pair C T)
    rintro (_ | ⟨⟩)
    · exact h₂
    · exact h₁
  · let d : ∀ i, pair C T i ⟶ Z := fun i ↦ match i with
      | none => b
      | some _ => a
    exact ⟨desc _ d, ι_desc _ _ _, ι_desc _ _ _⟩

private theorem preservesGeometricEquivalences_of_initial {I T : SCat.{u}} (init : IsInitial I)
    (k : I ⟶ T) : PreservesGeometricEquivalences k := by
  intro C C' D D' p j i F G i' hAttach hChange hF
  let s := isPushout_of_initial init k p
  let t := isPushout_of_initial init k (p ≫ F)
  let e : obj (pair C T) ≅ C' := s.isColimit.coconePointUniqueUpToIso hAttach.isColimit
  let e' : obj (pair D T) ≅ D' :=
    t.isColimit.coconePointUniqueUpToIso (hAttach.paste_vert hChange).isColimit
  let K := SimplicialCategoryCoproduct.map (pairMap (T := T) F)
  have hw : e.hom ≫ G = K ≫ e'.hom := by
    apply s.hom_ext
    · rw [← Category.assoc, show ι (pair C T) (some PUnit.unit) ≫ e.hom = j from
        s.isColimit.comp_coconePointUniqueUpToIso_hom hAttach.isColimit WalkingSpan.left,
        ← Category.assoc, show ι (pair C T) (some PUnit.unit) ≫ K =
          𝟙 T ≫ ι (pair D T) (some PUnit.unit) from ι_map _ _, Category.id_comp]
      exact (t.isColimit.comp_coconePointUniqueUpToIso_hom
        (hAttach.paste_vert hChange).isColimit WalkingSpan.left).symm
    · rw [← Category.assoc, show ι (pair C T) none ≫ e.hom = i from
        s.isColimit.comp_coconePointUniqueUpToIso_hom hAttach.isColimit WalkingSpan.right,
        ← Category.assoc, show ι (pair C T) none ≫ K = F ≫ ι (pair D T) none from ι_map _ _,
        Category.assoc, show ι (pair D T) none ≫ e'.hom = i' from
        t.isColimit.comp_coconePointUniqueUpToIso_hom
          (hAttach.paste_vert hChange).isColimit WalkingSpan.right]
      exact hChange.w
  apply comparison_of_iso e e' K G hw
  apply map_isGeometricEquivalence
  rintro (_ | j)
  · exact hF
  · exact EnrichedHomWordComparison.iso_isGeometricEquivalence (Iso.refl _)

private theorem preservesGeometricEquivalences_boundary (n : ℕ) :
    PreservesGeometricEquivalences (coherentRealization.{u}.map (boundary n).ι) := by
  cases n with
  | zero =>
    exact preservesGeometricEquivalences_of_initial
      ((LeanFormalizations.CompleteSegalSpaces.initialBoundaryZero).isInitialObj coherentRealization) _
  | succ m =>
    apply PreservesGeometricEquivalences.of_isPushout _
      (CoherentBoundaryAttachment.isPushout_realizedBoundaryCubeAttachment m)
    intro _ _ _ _ p _ _ _ _ _ hAttach hChange hF
    exact EnrichedHomWordComparison.isGeometricEquivalence_of_walkingArrowCobaseChange _ p
      hAttach hChange hF

open SimplicialCategoryFilteredColimits

private theorem injective_obj_of_isPushout {A B C P : SCat.{u}}
    {f : A ⟶ B} {p : A ⟶ C} {j : B ⟶ P} {i : C ⟶ P}
    (h : IsPushout f p j i) (hf : Function.Injective f.obj) : Function.Injective i.obj := by
  let := simplicialCategoryObjects_preservesColimits.{u}
  exact Types.pushoutCocone_inr_injective_of_isColimit (h.map simplicialCategoryObjects).isColimit hf

section Filtered

variable {J : Type u} [SmallCategory J] {E : J ⥤ SCat.{u}} {A C D : SCat.{u}}
  (a : (Functor.const J).obj A ⟶ E) (p : A ⟶ C)

private abbrev pushoutDiagram : J ⥤ SCat.{u} :=
  Under.lift E a ⋙ (Under.pushout p ⋙ Under.forget C)

@[reassoc (attr := simp)]
private theorem inl_pushoutDiagram_map {n m : J} (r : n ⟶ m) :
    pushout.inl (a.app n) p ≫ (pushoutDiagram a p).map r =
      E.map r ≫ pushout.inl (a.app m) p :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
private theorem inr_pushoutDiagram_map {n m : J} (r : n ⟶ m) :
    pushout.inr (a.app n) p ≫ (pushoutDiagram a p).map r = pushout.inr (a.app m) p :=
  pushout.inr_desc _ _ _

private theorem pushoutDiagram_injective (hE : InjectiveOnObjects E) :
    InjectiveOnObjects (pushoutDiagram a p) := by
  intro n m r
  have ho : IsPushout (a.app n ≫ E.map r) p (pushout.inl (a.app m) p)
      (pushout.inr (a.app n) p ≫ (pushoutDiagram a p).map r) := by
    erw [inr_pushoutDiagram_map a p r, ← a.naturality r, Functor.const_obj_map, Category.id_comp]
    exact IsPushout.of_hasPushout _ _
  exact injective_obj_of_isPushout
    (ho.of_left (inl_pushoutDiagram_map a p r).symm (IsPushout.of_hasPushout _ _)) (hE r)

private def pushoutCompareAt (F : C ⟶ D) (n : J) :
    pushout (a.app n) p ⟶ pushout (a.app n) (p ≫ F) :=
  pushout.desc (pushout.inl (a.app n) (p ≫ F))
    (F ≫ pushout.inr (a.app n) (p ≫ F)) (by rw [← Category.assoc, pushout.condition])

@[reassoc]
private theorem inl_pushoutCompareAt (F : C ⟶ D) (n : J) :
    pushout.inl (a.app n) p ≫ pushoutCompareAt a p F n = pushout.inl (a.app n) (p ≫ F) :=
  pushout.inl_desc _ _ _

@[reassoc]
private theorem inr_pushoutCompareAt (F : C ⟶ D) (n : J) :
    pushout.inr (a.app n) p ≫ pushoutCompareAt a p F n = F ≫ pushout.inr (a.app n) (p ≫ F) :=
  pushout.inr_desc _ _ _

private def pushoutCompare (F : C ⟶ D) : pushoutDiagram a p ⟶ pushoutDiagram a (p ≫ F) where
  app := pushoutCompareAt a p F
  naturality n m r := by
    apply pushout.hom_ext
    · change pushout.inl (a.app n) p ≫ (_ ≫ pushoutCompareAt a p F m) =
        pushout.inl (a.app n) p ≫ (pushoutCompareAt a p F n ≫ _)
      erw [inl_pushoutDiagram_map_assoc a p r, Category.assoc, inl_pushoutCompareAt a p F m,
        inl_pushoutCompareAt_assoc a p F n, inl_pushoutDiagram_map a (p ≫ F) r]
    · change pushout.inr (a.app n) p ≫ (_ ≫ pushoutCompareAt a p F m) =
        pushout.inr (a.app n) p ≫ (pushoutCompareAt a p F n ≫ _)
      erw [inr_pushoutDiagram_map_assoc a p r, inr_pushoutCompareAt a p F m,
        inr_pushoutCompareAt_assoc a p F n, inr_pushoutDiagram_map a (p ≫ F) r]

@[reassoc (attr := simp)]
private theorem inl_pushoutCompare (F : C ⟶ D) (n : J) :
    pushout.inl (a.app n) p ≫ (pushoutCompare a p F).app n = pushout.inl (a.app n) (p ≫ F) :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)]
private theorem inr_pushoutCompare (F : C ⟶ D) (n : J) :
    pushout.inr (a.app n) p ≫ (pushoutCompare a p F).app n = F ≫ pushout.inr (a.app n) (p ≫ F) :=
  pushout.inr_desc _ _ _

private theorem pushoutCompare_isPushout (F : C ⟶ D) (n : J) :
    IsPushout (pushout.inr (a.app n) p) F ((pushoutCompare a p F).app n)
      (pushout.inr (a.app n) (p ≫ F)) := by
  have h : IsPushout (a.app n) (p ≫ F) (pushout.inl (a.app n) p ≫ (pushoutCompare a p F).app n)
      (pushout.inr (a.app n) (p ≫ F)) := by
    rw [inl_pushoutCompare]
    exact IsPushout.of_hasPushout _ _
  exact h.of_top (inr_pushoutCompare a p F n) (IsPushout.of_hasPushout _ _)

variable (S : Cocone E) {k : A ⟶ S.pt} (ha : ∀ n, a.app n ≫ S.ι.app n = k)
  {P : SCat.{u}} {l : S.pt ⟶ P} {i : C ⟶ P} (q : IsPushout k p l i)

private abbrev pushedCocone : Cocone (pushoutDiagram a p) :=
  (Under.pushout p ⋙ Under.forget C).mapCocone (Under.liftCocone E a S k ha)

private abbrev pushedCoconeIso : pushout k p ≅ P :=
  (IsPushout.of_hasPushout k p).isColimit.coconePointUniqueUpToIso q.isColimit

private def originalPushoutCocone : Cocone (pushoutDiagram a p) :=
  (pushedCocone a p S ha).extend (pushedCoconeIso p S q).hom

private def originalPushoutCocone_isColimit [IsFiltered J] (hS : IsColimit S) :
    IsColimit (originalPushoutCocone a p S ha q) := by
  let := IsFiltered.isConnected J
  exact (isColimitOfPreserves (Under.pushout p ⋙ Under.forget C)
    (Under.isColimitLiftCocone E a S k ha hS)).ofIsoColimit
      (Cocone.ext (pushedCoconeIso p S q) (fun _ ↦ rfl))

@[reassoc (attr := simp)]
private theorem inl_originalPushoutCocone (n : J) :
    pushout.inl (a.app n) p ≫ (originalPushoutCocone a p S ha q).ι.app n = S.ι.app n ≫ l := by
  have he : pushout.inl (a.app n) p ≫ (pushedCocone a p S ha).ι.app n =
      S.ι.app n ≫ pushout.inl k p := pushout.inl_desc _ _ _
  change pushout.inl (a.app n) p ≫ (pushedCocone a p S ha).ι.app n ≫
    (pushedCoconeIso p S q).hom = _
  erw [← Category.assoc, he, Category.assoc]
  exact congrArg (S.ι.app n ≫ ·) ((IsPushout.of_hasPushout k p).isColimit
    |>.comp_coconePointUniqueUpToIso_hom q.isColimit WalkingSpan.left)

@[reassoc (attr := simp)]
private theorem inr_originalPushoutCocone (n : J) :
    pushout.inr (a.app n) p ≫ (originalPushoutCocone a p S ha q).ι.app n = i := by
  have he : pushout.inr (a.app n) p ≫ (pushedCocone a p S ha).ι.app n =
      pushout.inr k p := pushout.inr_desc _ _ _
  change pushout.inr (a.app n) p ≫ (pushedCocone a p S ha).ι.app n ≫
    (pushedCoconeIso p S q).hom = _
  erw [← Category.assoc, he]
  exact (IsPushout.of_hasPushout k p).isColimit.comp_coconePointUniqueUpToIso_hom
    q.isColimit WalkingSpan.right

include ha in
private theorem preservesGeometricEquivalences_of_filteredColimit [IsFiltered J]
    (hS : IsColimit S) (hE : InjectiveOnObjects E)
    (hStages : ∀ n, PreservesGeometricEquivalences (a.app n)) :
    PreservesGeometricEquivalences k := by
  intro C P D Q p l i F G i' hAttach hChange hF
  let hOuter := hAttach.paste_vert hChange
  let U := originalPushoutCocone a p S ha hAttach
  let V := originalPushoutCocone a (p ≫ F) S ha hOuter
  let η := pushoutCompare a p F
  have hw (n : J) : U.ι.app n ≫ G = η.app n ≫ V.ι.app n := by
    let v : pushout (a.app n) (p ≫ F) ⟶ Q := V.ι.app n
    apply pushout.hom_ext
    · have hv : pushout.inl (a.app n) (p ≫ F) ≫ v = S.ι.app n ≫ (l ≫ G) :=
        inl_originalPushoutCocone a (p ≫ F) S ha hOuter n
      exact (inl_originalPushoutCocone_assoc a p S ha hAttach n G).trans
        ((Category.assoc (S.ι.app n) l G).trans
          (hv.symm.trans (inl_pushoutCompare_assoc a p F n v).symm))
    · have hv : pushout.inr (a.app n) (p ≫ F) ≫ v = i' :=
        inr_originalPushoutCocone a (p ≫ F) S ha hOuter n
      exact (inr_originalPushoutCocone_assoc a p S ha hAttach n G).trans (hChange.w.trans
        ((congrArg (F ≫ ·) hv.symm).trans
          (inr_pushoutCompare_assoc a p F n v).symm))
  exact isGeometricEquivalence_of_filteredColimit (pushoutDiagram_injective a p hE)
    (pushoutDiagram_injective a (p ≫ F) hE) η U V
    (originalPushoutCocone_isColimit a p S ha hAttach hS)
    (originalPushoutCocone_isColimit a (p ≫ F) S ha hOuter hS) G hw
    (fun n ↦ hStages n (IsPushout.of_hasPushout _ _) (pushoutCompare_isPushout a p F n) hF)

end Filtered

open HomotopicalAlgebra

private def Admissible {A B : SCat.{u}} (f : A ⟶ B) : Prop :=
  PreservesGeometricEquivalences f ∧ Function.Injective f.obj

private theorem admissible_of_isIso {A B : SCat.{u}} (f : A ⟶ B) [IsIso f] : Admissible f :=
  ⟨preservesGeometricEquivalences_of_isIso f,
    (mono_iff_injective (simplicialCategoryObjects.map f)).1 inferInstance⟩

private theorem Admissible.comp {A B T : SCat.{u}} {f : A ⟶ B} {g : B ⟶ T}
    (hf : Admissible f) (hg : Admissible g) : Admissible (f ≫ g) :=
  ⟨hf.1.comp hg.1, hg.2.comp hf.2⟩

private theorem Admissible.of_isPushout {A B C P : SCat.{u}}
    {f : A ⟶ B} {p : A ⟶ C} {j : B ⟶ P} {i : C ⟶ P}
    (hf : Admissible f) (h : IsPushout f p j i) : Admissible i :=
  ⟨hf.1.of_isPushout h, injective_obj_of_isPushout h hf.2⟩

private theorem injective_obj_realization_map {K L : SSet.{u}} (f : K ⟶ L) [Mono f] :
    Function.Injective (coherentRealization.map f).obj := by
  have h (x : coherentRealization.obj K) :
      coherentRealizationObjectsIso.{u}.hom.app L ((coherentRealization.map f).obj x) =
        f.app (op ⦋0⦌) (coherentRealizationObjectsIso.{u}.hom.app K x) :=
    congrArg (fun g ↦ g x) (coherentRealizationObjectsIso.{u}.hom.naturality f)
  have hf := (mono_iff_injective (f.app (op ⦋0⦌))).1
    ((NatTrans.mono_iff_mono_app f).1 inferInstance _)
  have he : Function.Injective (coherentRealizationObjectsIso.{u}.hom.app K) :=
    (mono_iff_injective _).1 inferInstance
  intro x y hxy
  apply he
  apply hf
  exact (h x).symm.trans ((congrArg (coherentRealizationObjectsIso.{u}.hom.app L) hxy).trans (h y))

private theorem admissible_boundary (d : ℕ) :
    Admissible (coherentRealization.{u}.map (boundary d).ι) :=
  ⟨preservesGeometricEquivalences_boundary d, injective_obj_realization_map _⟩

private theorem admissible_finset_diagram {I : Type u} (D : Finset I ⥤ SCat.{u})
    [DecidableEq I] (h : ∀ (s : Finset I) (i : I) (_ : i ∉ s),
      Admissible (D.map (homOfLE (Finset.subset_insert i s)))) {s t : Finset I} (r : s ⟶ t) :
    Admissible (D.map r) := by
  have hu (v : Finset I) : Admissible (D.map (homOfLE (Finset.subset_union_left (s₂ := v)) :
      s ⟶ s ∪ v)) := by
    induction v using Finset.induction_on with
    | empty =>
      have e : (homOfLE Finset.subset_union_left : s ⟶ s ∪ ∅) =
          (eqToIso (Finset.union_empty s).symm).hom := Subsingleton.elim _ _
      rw [e]
      exact admissible_of_isIso _
    | @insert i v _ ih =>
      have he : s ∪ insert i v = insert i (s ∪ v) := Finset.union_insert i s v
      let a : s ⟶ s ∪ v := homOfLE Finset.subset_union_left
      let b : s ∪ v ⟶ insert i (s ∪ v) := homOfLE (Finset.subset_insert _ _)
      have hb : Admissible (D.map b) := by
        by_cases hi : i ∈ s ∪ v
        · let e : s ∪ v ≅ insert i (s ∪ v) := eqToIso (Finset.insert_eq_of_mem hi).symm
          have hb : b = e.hom := Subsingleton.elim _ _
          rw [hb]
          exact admissible_of_isIso _
        · exact h _ _ hi
      have hr : (homOfLE Finset.subset_union_left : s ⟶ s ∪ insert i v) =
          a ≫ b ≫ (eqToIso he).inv := Subsingleton.elim _ _
      rw [hr, D.map_comp, D.map_comp]
      exact ih.comp (hb.comp (admissible_of_isIso _))
  let e : s ∪ t ≅ t := eqToIso (Finset.union_eq_right.mpr (leOfHom r))
  have hr : r = homOfLE Finset.subset_union_left ≫ e.hom := Subsingleton.elim _ _
  rw [hr, D.map_comp]
  exact (hu t).comp (admissible_of_isIso _)

private theorem preservesGeometricEquivalences_realizedAttachCells {X Y : SSet.{u}} {f : X ⟶ Y}
    {d : ℕ} (c : AttachCells.{u} (fun (_ : Unit) ↦ (boundary d).ι) f) :
    PreservesGeometricEquivalences (coherentRealization.map f) := by
  classical
  let E := c.finitePartialAttachmentDiagram ⋙ coherentRealization
  let a : (Functor.const (Finset c.ι)).obj (coherentRealization.obj X) ⟶ E :=
    { app s := coherentRealization.map (c.partialBase (s : Set c.ι))
      naturality s t r := by
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, ← Functor.map_comp]
        exact congrArg coherentRealization.map (c.partialBase_transition _).symm }
  let S := coherentRealization.mapCocone c.finitePartialAttachmentCocone
  have wk (s : Finset c.ι) : a.app s ≫ S.ι.app s = coherentRealization.map f := by
    change coherentRealization.map (c.partialBase (s : Set c.ι)) ≫
      coherentRealization.map (c.finitePartialAttachmentCocone.ι.app s) = _
    erw [← Functor.map_comp, c.partialBase_comp_finitePartialAttachmentCocone]; rfl
  have hin {s t : Finset c.ι} (r : s ⟶ t) : Admissible (E.map r) :=
    admissible_finset_diagram E (fun s i hi ↦ (admissible_boundary d).of_isPushout
      ((c.finitePartialAttachmentDiagram_isPushout_insert s i hi).map coherentRealization)) r
  refine preservesGeometricEquivalences_of_filteredColimit a S wk
    (isColimitOfPreserves coherentRealization c.finitePartialAttachmentIsColimit)
    (fun _ _ r ↦ (hin r).2) fun s ↦ ?_
  have h₀ : IsIso (c.partialBase (↑(∅ : Finset c.ι) : Set c.ι)) := by
    rw [Finset.coe_empty]
    have : IsIso (c.partialBase ∅ ≫ c.partialAttachmentEmptyIso.hom) := by
      rw [c.partialBase_comp_emptyIso]
      infer_instance
    exact IsIso.of_isIso_comp_right _ c.partialAttachmentEmptyIso.hom
  have ha : a.app (∅ : Finset c.ι) ≫ E.map (homOfLE (Finset.empty_subset s)) = a.app s := by
    change coherentRealization.map _ ≫ coherentRealization.map _ = coherentRealization.map _
    erw [← Functor.map_comp, c.partialBase_transition]; rfl
  rw [← ha]
  exact (preservesGeometricEquivalences_of_isIso (coherentRealization.map (c.partialBase _))).comp
    (hin _).1

private theorem preservesGeometricEquivalences_realization_map {X Y : SSet.{u}} (f : X ⟶ Y)
    [Mono f] : PreservesGeometricEquivalences (coherentRealization.map f) := by
  let c := SSet.relativeCellComplexOfMono f
  let E := c.F ⋙ coherentRealization
  let a : (Functor.const ℕ).obj (coherentRealization.obj X) ⟶ E :=
    { app n := coherentRealization.map (c.isoBot.inv ≫ c.F.map (homOfLE (Nat.zero_le n)))
      naturality n m r := by
        erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map,
          ← Functor.map_comp, Category.assoc] }
  let raw := Cocone.mk Y c.incl
  let S := coherentRealization.mapCocone raw
  have wk (n : ℕ) : a.app n ≫ S.ι.app n = coherentRealization.map f := by
    change coherentRealization.map _ ≫ coherentRealization.map (c.incl.app n) = _
    erw [← Functor.map_comp, Category.assoc, c.incl.naturality, Functor.const_obj_map,
      Category.comp_id]
    exact congrArg coherentRealization.map c.fac
  have step (n : ℕ) : PreservesGeometricEquivalences
      (E.map (homOfLE (Nat.le_succ n) : n ⟶ n + 1)) :=
    preservesGeometricEquivalences_realizedAttachCells (c.attachCells n (not_isMax n))
  have stages (n m : ℕ) (r : n ⟶ m) : PreservesGeometricEquivalences (E.map r) := by
    induction m with
    | zero =>
      obtain rfl := Nat.eq_zero_of_le_zero (leOfHom r)
      rw [show r = 𝟙 0 from Subsingleton.elim _ _]
      exact preservesGeometricEquivalences_of_isIso _
    | succ m ih =>
      by_cases h : n ≤ m
      · rw [show r = homOfLE h ≫ homOfLE (Nat.le_succ m) from Subsingleton.elim _ _, E.map_comp]
        exact (ih _).comp (step m)
      · have hnm := leOfHom r
        have e : n = m + 1 := by omega
        subst n
        rw [show r = 𝟙 (m + 1) from Subsingleton.elim _ _]
        exact preservesGeometricEquivalences_of_isIso _
  have hi {n m : ℕ} (r : n ⟶ m) : Function.Injective (E.map r).obj := by
    have : Mono (c.F.map r) :=
      inferInstanceAs (Mono (Subcomplex.homOfLE ((SSet.skeletonOfMono f).monotone (leOfHom r))))
    exact injective_obj_realization_map (c.F.map r)
  let e : ULift.{u} ℕ ≌ ℕ :=
    (show ULift.{u} ℕ ≃o ℕ from ⟨Equiv.ulift, Iff.rfl⟩).equivalence
  refine preservesGeometricEquivalences_of_filteredColimit (Functor.whiskerLeft e.functor a)
    (S.whisker e.functor) (fun n ↦ wk n.down)
    (isColimitOfPreserves coherentRealization (c.isColimit.whiskerEquivalence e))
    (fun _ _ r ↦ hi (e.functor.map r)) (fun n ↦ ?_)
  change PreservesGeometricEquivalences
    (coherentRealization.map (c.isoBot.inv ≫ c.F.map (homOfLE (Nat.zero_le n.down))))
  rw [Functor.map_comp]
  exact (preservesGeometricEquivalences_of_isIso _).comp
    (stages 0 n.down (homOfLE (Nat.zero_le n.down)))

/-- Cobase change along a pushout of the coherent realization of a simplicial
monomorphism preserves geometric equivalence on the original comparison map. -/
theorem isGeometricEquivalence_of_realizedMonoCobaseChange {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f]
    {C C' D D' : SmallSimplicialCategory.{u}} {p : coherentRealization.obj X ⟶ C}
    {j : coherentRealization.obj Y ⟶ C'} {i : C ⟶ C'} {F : C ⟶ D} {G : C' ⟶ D'}
    {i' : D ⟶ D'} (hAttach : IsPushout (coherentRealization.map f) p j i)
    (hChange : IsPushout i F G i') (hF : SimplicialFunctor.IsGeometricEquivalence F) :
    SimplicialFunctor.IsGeometricEquivalence G :=
  preservesGeometricEquivalences_realization_map f hAttach hChange hF

end

end HigherToposTheory.CoherentRealizationCobaseChange
