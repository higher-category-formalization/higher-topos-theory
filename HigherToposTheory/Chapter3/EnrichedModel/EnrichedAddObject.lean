module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCoproducts
public import HigherToposTheory.Chapter3.EnrichedModel.FilteredEnrichedWeakEquivalences
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra MorphismProperty

namespace HigherToposTheory.EnrichedModel.EnrichedCoproducts

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V] [HasInitial V]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorLeft v)]
  [∀ v : V, PreservesColimit (Functor.empty.{0} V) (tensorRight v)]

variable {I : Type w} {C D : I → EnrichedCat.{w,u,w} V}

def sumMap (f : ∀ i, C i ⟶ D i) : obj C ⟶ obj D :=
  desc C (fun i ↦ f i ≫ ι D i)

@[reassoc]
theorem ι_sumMap (f : ∀ i, C i ⟶ D i) (i : I) :
    ι C i ≫ sumMap f = f i ≫ ι D i :=
  ι_desc _ _ i

set_option backward.isDefEq.respectTransparency false in
theorem sumMap_weakEquivalence [ModelCategory V] [(weakEquivalences V).IsMonoidal]
    (f : ∀ i, C i ⟶ D i) (h : ∀ i, enrichedWeakEquivalences V (f i)) :
    enrichedWeakEquivalences V (sumMap f) := by
  constructor
  · rintro ⟨i,a⟩ ⟨j,b⟩
    by_cases e : i = j
    · subst j
      have h₁ := (h i).1 a b
      have h₂ : IsIso (eqToHom (hom_same C i a b)) := inferInstance
      have h₃ : IsIso (eqToHom (hom_same D i ((f i).obj a) ((f i).obj b)).symm) := inferInstance
      change WeakEquivalence (descMap C (fun j ↦ f j ≫ ι D j) ⟨i,a⟩ ⟨i,b⟩)
      rw [descMap_same]
      change WeakEquivalence (eqToHom (hom_same C i a b) ≫
        (f i).map a b ≫ eqToHom (hom_same D i ((f i).obj a) ((f i).obj b)).symm)
      infer_instance
    · have : IsIso ((sumMap f).map ⟨i,a⟩ ⟨j,b⟩) :=
        isIso_of_isInitial (homInitial C a b e)
          (homInitial D ((f i).obj a) ((f j).obj b) e) _
      infer_instance
  · refine ⟨?_⟩
    intro y
    obtain ⟨i,b⟩ := (show obj D from y)
    obtain ⟨a, ⟨e⟩⟩ := (h i).2.mem_essImage b
    exact ⟨⟨i,a⟩, ⟨(forgetHo (ι D i)).mapIso e⟩⟩

variable (V) in
def emptyIsInitial : IsInitial (empty.{w,w,u} V) :=
  IsInitial.ofUniqueHom (fromEmpty V) (fun _ _ ↦ EnrichedFunctor.ext V
    (fun a ↦ a.elim) (fun a _ ↦ a.elim))

abbrev adjoiningFamily (C : EnrichedCat.{w,u,w} V) : ULift.{w} Bool → EnrichedCat.{w,u,w} V
  | ⟨false⟩ => C
  | ⟨true⟩ => point V

abbrev adjoining (C : EnrichedCat.{w,u,w} V) := obj (adjoiningFamily C)
abbrev incl (C : EnrichedCat.{w,u,w} V) : C ⟶ adjoining C := ι (adjoiningFamily C) ⟨false⟩
abbrev newPoint (C : EnrichedCat.{w,u,w} V) : point V ⟶ adjoining C :=
  ι (adjoiningFamily C) ⟨true⟩

def adjoiningMap {C D : EnrichedCat.{w,u,w} V} (g : C ⟶ D) : adjoining C ⟶ adjoining D :=
  sumMap (fun | ⟨false⟩ => g | ⟨true⟩ => 𝟙 (point V))

theorem adjoiningMap_weakEquivalence [ModelCategory V] [(weakEquivalences V).IsMonoidal]
    {C D : EnrichedCat.{w,u,w} V} (g : C ⟶ D) (hg : enrichedWeakEquivalences V g) :
    enrichedWeakEquivalences V (adjoiningMap g) :=
  sumMap_weakEquivalence _ (fun
    | ⟨false⟩ => hg
    | ⟨true⟩ => enrichedWeakEquivalences_containsIsomorphisms _ (isomorphisms.infer_property _))

theorem adjoiningPushout (C : EnrichedCat.{w,u,w} V) (a : empty V ⟶ C) :
    IsPushout (addObject V) a (newPoint C) (incl C) := by
  have h : IsColimit (BinaryCofan.mk (newPoint C) (incl C)) := by
    apply BinaryCofan.IsColimit.mk _ (fun fl fr ↦ desc (adjoiningFamily C)
      (fun | ⟨false⟩ => fr | ⟨true⟩ => fl))
    · intro T fl fr
      exact ι_desc (adjoiningFamily C) (fun | ⟨false⟩ => fr | ⟨true⟩ => fl) ⟨true⟩
    · intro T fl fr
      exact ι_desc (adjoiningFamily C) (fun | ⟨false⟩ => fr | ⟨true⟩ => fl) ⟨false⟩
    · intro T fl fr m hl hr
      apply hom_ext (adjoiningFamily C)
      rintro ⟨_ | _⟩
      · exact hr.trans (ι_desc (adjoiningFamily C) (fun | ⟨false⟩ => fr | ⟨true⟩ => fl) ⟨false⟩).symm
      · exact hl.trans (ι_desc (adjoiningFamily C) (fun | ⟨false⟩ => fr | ⟨true⟩ => fl) ⟨true⟩).symm
  exact ⟨⟨(emptyIsInitial V).hom_ext _ _⟩, ⟨isPushoutOfIsInitialIsCoproduct
    (newPoint C) (incl C) (addObject V) a (emptyIsInitial V) h⟩⟩

set_option backward.isDefEq.respectTransparency false in
/-- The add-object generator preserves the actual enriched weak equivalences in the
two-pushout condition, with arbitrary choices of both pushouts. -/
theorem addObject_preservesWeakEquivalencesAfterPushout [ModelCategory V]
    [(weakEquivalences V).IsMonoidal] :
    HigherToposTheory.preservesWeakEquivalencesAfterPushout
      (enrichedWeakEquivalences.{w,w,u} V) (addObject.{w,w,u} V) := by
  intro C C' D D' a b i g g' i' s t hg
  let p := adjoiningPushout C a
  let q := adjoiningPushout D (a ≫ g)
  have sq := s.paste_vert t
  let e := s.isoIsPushout _ _ p
  let e' := sq.isoIsPushout _ _ q
  have eb : b ≫ e.hom = newPoint C := IsPushout.inl_isoIsPushout_hom _ _ s p
  have ei : i ≫ e.hom = incl C := IsPushout.inr_isoIsPushout_hom _ _ s p
  have eb' : (b ≫ g') ≫ e'.hom = newPoint D :=
    IsPushout.inl_isoIsPushout_hom _ _ sq q
  have ei' : i' ≫ e'.hom = incl D :=
    IsPushout.inr_isoIsPushout_hom _ _ sq q
  have h : g' ≫ e'.hom = e.hom ≫ adjoiningMap g := by
    apply s.hom_ext
    · rw [← Category.assoc, eb', ← Category.assoc, eb]
      exact (ι_sumMap (C := adjoiningFamily C) (D := adjoiningFamily D) (fun | ⟨false⟩ => g | ⟨true⟩ => 𝟙 (point V)) ⟨true⟩).trans (Category.id_comp _) |>.symm
    · rw [← Category.assoc, t.w, Category.assoc, ei', ← Category.assoc, ei]
      exact (ι_sumMap (C := adjoiningFamily C) (D := adjoiningFamily D) (fun | ⟨false⟩ => g | ⟨true⟩ => 𝟙 (point V)) ⟨false⟩).symm
  have he : IsIso e.hom := e.isIso_hom
  have he' : IsIso e'.hom := e'.isIso_hom
  exact (cancel_right_of_respectsIso (enrichedWeakEquivalences V) _ _).mp
    (h.symm ▸ RespectsIso.precomp _ _ _ (adjoiningMap_weakEquivalence g hg))

end

end HigherToposTheory.EnrichedModel.EnrichedCoproducts
