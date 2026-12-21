module

public import HigherToposTheory.Chapter3.EnrichedModel.TotalTests

@[expose] public section

open CategoryTheory Limits ConcreteCategory

universe w u v

namespace HigherToposTheory.EnrichedModel

noncomputable section

variable {C : Type u} [Category.{v} C]

def testProduct (A B : C ⥤ Type w) : C ⥤ Type w where
  obj X := A.obj X × B.obj X
  map f := ↾fun x ↦ (A.map f x.1, B.map f x.2)
  map_id X := by ext x <;> simp
  map_comp f g := by ext x <;> simp

def testEqualities {A B₀ B₁ : C ⥤ Type w}
    (α₀ β₀ : A ⟶ B₀) (α₁ β₁ : A ⟶ B₁) : C ⥤ Type w where
  obj X := {x : A.obj X // α₀.app X x = β₀.app X x ∧ α₁.app X x = β₁.app X x}
  map f := ↾fun x ↦ ⟨A.map f x.val,
    (congr_hom (α₀.naturality f) x.val).trans
      ((congrArg (B₀.map f) x.prop.1).trans (congr_hom (β₀.naturality f) x.val).symm),
    (congr_hom (α₁.naturality f) x.val).trans
      ((congrArg (B₁.map f) x.prop.2).trans (congr_hom (β₁.naturality f) x.val).symm)⟩
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact congr_hom (A.map_id X) x.val
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    exact congr_hom (A.map_comp f g) x.val

variable {J : Type w} [SmallCategory J] [IsFiltered J] {D : J ⥤ C} {c : Cocone D}

omit [IsFiltered J] in
theorem colimitLeg_map (A : C ⥤ Type w) {j k : J} (f : j ⟶ k) (x : A.obj (D.obj j)) :
    A.map (c.ι.app k) (A.map (D.map f) x) = A.map (c.ι.app j) x :=
  congr_hom ((A.map_comp _ _).symm.trans (congrArg A.map (c.w f))) x

def isColimit_testProduct {A B : C ⥤ Type w} (hA : IsColimit (A.mapCocone c))
    (hB : IsColimit (B.mapCocone c)) : IsColimit ((testProduct A B).mapCocone c) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨x,y⟩
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hA x
    obtain ⟨k, b, hb⟩ := Types.jointly_surjective_of_isColimit hB y
    let f := IsFiltered.leftToMax j k
    let g := IsFiltered.rightToMax j k
    exact ⟨_, (A.map (D.map f) a, B.map (D.map g) b),
      Prod.ext (ha.symm.trans (colimitLeg_map A f a).symm)
        (hb.symm.trans (colimitLeg_map B g b).symm)⟩
  · rintro j ⟨a,b⟩ ⟨a',b'⟩ e
    obtain ⟨k, f, eA⟩ := (Types.FilteredColimit.isColimit_eq_iff' hA a a').1 (congrArg Prod.fst e)
    have eB := (colimitLeg_map B f b).trans ((congrArg Prod.snd e).trans
      (colimitLeg_map B f b').symm)
    obtain ⟨l, g, hB'⟩ := (Types.FilteredColimit.isColimit_eq_iff' hB _ _).1 eB
    refine ⟨l, f ≫ g, ?_⟩
    change (A.map (D.map (f ≫ g)) a, B.map (D.map (f ≫ g)) b) =
      (A.map (D.map (f ≫ g)) a', B.map (D.map (f ≫ g)) b')
    simp only [D.map_comp, Functor.map_comp, ConcreteCategory.comp_apply]
    exact Prod.ext (congrArg (A.map (D.map g)) eA) hB'

def isColimit_testEqualities {A B₀ B₁ : C ⥤ Type w}
    (α₀ β₀ : A ⟶ B₀) (α₁ β₁ : A ⟶ B₁)
    (hA : IsColimit (A.mapCocone c)) (hB₀ : IsColimit (B₀.mapCocone c))
    (hB₁ : IsColimit (B₁.mapCocone c)) :
    IsColimit ((testEqualities α₀ β₀ α₁ β₁).mapCocone c) := by
  apply Types.FilteredColimit.isColimitOf'
  · rintro ⟨x, hx₀, hx₁⟩
    obtain ⟨j, a, ha⟩ := Types.jointly_surjective_of_isColimit hA x
    have getStage {B : C ⥤ Type w} (α β : A ⟶ B) (hB : IsColimit (B.mapCocone c))
        {j : J} (a : A.obj (D.obj j)) (e : α.app c.pt (A.map (c.ι.app j) a) =
          β.app c.pt (A.map (c.ι.app j) a)) :
        ∃ (k : J) (f : j ⟶ k), α.app (D.obj k) (A.map (D.map f) a) =
          β.app (D.obj k) (A.map (D.map f) a) := by
      have e' := (congr_hom (α.naturality (c.ι.app j)) a).symm.trans
        (e.trans (congr_hom (β.naturality (c.ι.app j)) a))
      obtain ⟨k, f, h⟩ := (Types.FilteredColimit.isColimit_eq_iff' hB _ _).1 e'
      exact ⟨k, f, (congr_hom (α.naturality (D.map f)) a).trans
        (h.trans (congr_hom (β.naturality (D.map f)) a).symm)⟩
    obtain ⟨k, f, hf⟩ := getStage α₀ β₀ hB₀ a (ha.symm ▸ hx₀)
    let a' := A.map (D.map f) a
    have ha' : A.map (c.ι.app k) a' = x := (colimitLeg_map A f a).trans ha
    obtain ⟨l, g, hg⟩ := getStage α₁ β₁ hB₁ a' (ha'.symm ▸ hx₁)
    have hf' := (congr_hom (α₀.naturality (D.map g)) a').trans
      ((congrArg (B₀.map (D.map g)) hf).trans
        (congr_hom (β₀.naturality (D.map g)) a').symm)
    exact ⟨l, ⟨A.map (D.map g) a', hf', hg⟩,
      Subtype.ext ((colimitLeg_map A g a').trans ha').symm⟩
  · intro j x y e
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hA x.val y.val).1
      (congrArg Subtype.val e)
    exact ⟨k, f, Subtype.ext hf⟩

end

end HigherToposTheory.EnrichedModel
