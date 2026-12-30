module

public import HigherToposTheory.Chapter2.OrdinaryCorrespondenceComposition
public import Mathlib.CategoryTheory.EqToHom

/-!
# The collage of a composite correspondence as a pushout

[HTT §2.3.1, April 9, 2017, printed p. 98 (PDF p. 116)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=116):
"If we view `F` as determining a category `C ⋆_F C'` and `G` as determining a category
`C' ⋆_G C''`, then `C ⋆_{G ∘ F} C''` is obtained by forming the pushout
`(C ⋆_F C') ⊔_{C'} (C' ⋆_G C'')` and then discarding the objects of `C'`."

* `CompositeCollage F G` is the triple collage of `(F, G, G ∘ F, 𝟙)`. The collages of `F` and `G`
  include into it (`pushoutLeft`, `pushoutRight`) and agree on the middle category
  (`pushout_condition`).
* `pushoutDesc`, `pushoutLeft_comp_pushoutDesc`, `pushoutRight_comp_pushoutDesc` and
  `pushout_hom_ext` show that it is the strict pushout of categories: a pair of functors that agree
  on the middle category extends uniquely.
* `outerInclusion` identifies the collage of `H` with the full subcategory of a triple collage on
  the objects outside the middle layer (`outerEquivalence`, for any `H` and `α`). For `H = G ∘ F`
  it is `compositeOuterEquivalence`, the passage "discarding the objects of `C'`".

The middle category has its objects in the universe of the hom sets, as in
`OrdinaryCorrespondenceComposition`. The test category of the pushout is universe polymorphic.
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w u₁ v₁

namespace HigherToposTheory.OrdinaryCorrespondence

section Inclusions

variable {C : Type v} {D : Type w} [Category.{u} C] [Category.{u} D] (M : Correspondence C D)

/-- The inclusion of the source category into the collage. -/
def collageInl : C ⥤ Collage M where
  obj := Sum.inl
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The inclusion of the target category into the collage. -/
def collageInr : D ⥤ Collage M where
  obj := Sum.inr
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- An element of the correspondence as an arrow of the collage. -/
def collageMixed {c : C} {d : D} (m : M.obj (op c, d)) :
    (collageInl M).obj c ⟶ (collageInr M).obj d := m

theorem collageInl_map_comp_collageMixed {c c' : C} {d : D} (f : c ⟶ c') (m : M.obj (op c', d)) :
    (collageInl M).map f ≫ collageMixed M m = collageMixed M (leftAction M f m) := rfl

theorem collageMixed_comp_collageInr_map {c : C} {d d' : D} (m : M.obj (op c, d)) (g : d ⟶ d') :
    collageMixed M m ≫ (collageInr M).map g = collageMixed M (rightAction M m g) := rfl

end Inclusions

section Pushout

variable {C : Type v} {D : Type u} {E : Type w} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E)

/-- The category over `[2]` determined by `F`, `G` and their composite, with the identity
comparison map. -/
abbrev CompositeCollage : Type (max v u w) :=
  TripleCollage F G (Correspondence.comp F G) (𝟙 _)

theorem compApp_id {c : C} {d : D} {e : E} (m : F.obj (op c, d)) (n : G.obj (op d, e)) :
    compApp F G (Correspondence.comp F G) (𝟙 _) m n = compMk F G m n := rfl

/-- The inclusion of the collage of `F` into the composite collage. -/
def pushoutLeft : Collage F ⥤ CompositeCollage F G where
  obj := fun x => match x with
    | .inl c => .inl c
    | .inr d => .inr (.inl d)
  map := by
    rintro (a | a) (b | b) f
    · exact f
    · exact f
    · exact f
    · exact f
  map_id := by rintro (a | a) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    all_goals try rfl
    · change leftAction F f g = leftAction F f (rightAction F g (𝟙 c))
      rw [rightAction_id]
    · change rightAction F f g = leftAction F (𝟙 a) (rightAction F f g)
      rw [leftAction_id]

/-- The inclusion of the collage of `G` into the composite collage. -/
def pushoutRight : Collage G ⥤ CompositeCollage F G where
  obj := Sum.inr
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The two inclusions agree on the middle category. -/
theorem pushout_condition :
    collageInr F ⋙ pushoutLeft F G = collageInl G ⋙ pushoutRight F G := rfl

section Desc

variable {F G}
variable {Y : Type u₁} [Category.{v₁} Y] (Φ : Collage F ⥤ Y) (Ψ : Collage G ⥤ Y)
variable (h : collageInr F ⋙ Φ = collageInl G ⋙ Ψ)

include h in
theorem pushout_obj_eq (d : D) : Φ.obj ((collageInr F).obj d) = Ψ.obj ((collageInl G).obj d) :=
  Functor.congr_obj h d

include h in
theorem pushout_map_eq {d d' : D} (g : d ⟶ d') :
    Φ.map ((collageInr F).map g) ≫ eqToHom (pushout_obj_eq Φ Ψ h d') =
      eqToHom (pushout_obj_eq Φ Ψ h d) ≫ Ψ.map ((collageInl G).map g) := by
  have h' := Functor.congr_hom h g
  simp only [Functor.comp_map] at h'
  rw [h']
  simp

/-- The value of the induced functor on an arrow from the first to the last layer. -/
def pushoutDescMixed (c : C) (e : E) :
    CompObj F G c e → (Φ.obj ((collageInl F).obj c) ⟶ Ψ.obj ((collageInr G).obj e)) :=
  compLift F G
    (fun d m n => Φ.map (collageMixed F m) ≫ eqToHom (pushout_obj_eq Φ Ψ h d) ≫
      Ψ.map (collageMixed G n)) (by
    intro d d' m g n
    rw [← collageMixed_comp_collageInr_map, ← collageInl_map_comp_collageMixed, Φ.map_comp,
      Ψ.map_comp, Category.assoc, reassoc_of% (pushout_map_eq Φ Ψ h g)])

theorem pushoutDescMixed_compMk {c : C} {d : D} {e : E} (m : F.obj (op c, d))
    (n : G.obj (op d, e)) :
    pushoutDescMixed Φ Ψ h c e (compMk F G m n) =
      Φ.map (collageMixed F m) ≫ eqToHom (pushout_obj_eq Φ Ψ h d) ≫ Ψ.map (collageMixed G n) :=
  rfl

/-- The object part of the induced functor. -/
def pushoutDescObj : CompositeCollage F G → Y
  | .inl c => Φ.obj (.inl c)
  | .inr x => Ψ.obj x

/-- The arrow part of the induced functor. -/
def pushoutDescMap : ∀ {x y : CompositeCollage F G}, (x ⟶ y) →
    (pushoutDescObj Φ Ψ x ⟶ pushoutDescObj Φ Ψ y)
  | .inl _, .inl _ => fun f => Φ.map ((collageInl F).map f)
  | .inl _, .inr (.inl d) => fun m => Φ.map (collageMixed F m) ≫ eqToHom (pushout_obj_eq Φ Ψ h d)
  | .inl c, .inr (.inr e) => fun k => pushoutDescMixed Φ Ψ h c e k
  | .inr _, .inl _ => fun f => PEmpty.elim f
  | .inr x, .inr y => fun f => Ψ.map (show x ⟶ y from f)

/-- The functor out of the composite collage induced by two functors that agree on the middle
category. -/
def pushoutDesc : CompositeCollage F G ⥤ Y where
  obj := pushoutDescObj Φ Ψ
  map f := pushoutDescMap Φ Ψ h f
  map_id := by
    rintro (c | x)
    · exact Φ.map_id _
    · exact Ψ.map_id _
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    · exact Φ.map_comp ((collageInl F).map f) ((collageInl F).map g)
    · rcases c with d | e
      · change a ⟶ b at f
        change F.obj (op b, d) at g
        change Φ.map (collageMixed F (leftAction F f (rightAction F g (𝟙 d)))) ≫ eqToHom _ =
          Φ.map ((collageInl F).map f) ≫ Φ.map (collageMixed F g) ≫ eqToHom _
        rw [rightAction_id, ← collageInl_map_comp_collageMixed, Φ.map_comp, Category.assoc]
      · induction g using compObj_induction with
        | _ d m n =>
          change pushoutDescMixed Φ Ψ h a e
              (compMap F G f (𝟙 e) (compMap F G (𝟙 b) (𝟙 e) (compMk F G m n))) =
            Φ.map ((collageInl F).map f) ≫ pushoutDescMixed Φ Ψ h b e (compMk F G m n)
          simp only [compMap_compMk, pushoutDescMixed_compMk, leftAction_id, rightAction_id]
          rw [← collageInl_map_comp_collageMixed, Φ.map_comp, Category.assoc]
    · rcases b with d | e <;> rcases c with d' | e'
      · change F.obj (op a, d) at f
        change d ⟶ d' at g
        change Φ.map (collageMixed F (leftAction F (𝟙 a) (rightAction F f g))) ≫ eqToHom _ =
          (Φ.map (collageMixed F f) ≫ eqToHom _) ≫ Ψ.map ((collageInl G).map g)
        rw [leftAction_id, ← collageMixed_comp_collageInr_map, Φ.map_comp, Category.assoc,
          Category.assoc, pushout_map_eq Φ Ψ h g]
      · change F.obj (op a, d) at f
        change G.obj (op d, e') at g
        change pushoutDescMixed Φ Ψ h a e' (compMap F G (𝟙 a) (𝟙 e') (compMk F G f g)) =
          (Φ.map (collageMixed F f) ≫ eqToHom _) ≫ Ψ.map (collageMixed G g)
        simp only [compMap_compMk, pushoutDescMixed_compMk, leftAction_id, rightAction_id,
          Category.assoc]
      · exact PEmpty.elim g
      · induction f using compObj_induction with
        | _ d m n =>
          change pushoutDescMixed Φ Ψ h a e'
              (compMap F G (𝟙 a) (𝟙 e') (compMap F G (𝟙 a) g (compMk F G m n))) =
            pushoutDescMixed Φ Ψ h a e (compMk F G m n) ≫ Ψ.map ((collageInr G).map g)
          simp only [compMap_compMk, pushoutDescMixed_compMk, leftAction_id, rightAction_id,
            Category.assoc]
          rw [← collageMixed_comp_collageInr_map, Ψ.map_comp]
    · exact Ψ.map_comp f g

/-- The induced functor restricts to the first given functor. -/
theorem pushoutLeft_comp_pushoutDesc : pushoutLeft F G ⋙ pushoutDesc Φ Ψ h = Φ := by
  refine Functor.ext ?_ ?_
  · rintro (c | d)
    · rfl
    · exact (pushout_obj_eq Φ Ψ h d).symm
  · rintro (a | a) (b | b) f
    · change Φ.map f = eqToHom rfl ≫ Φ.map f ≫ eqToHom rfl
      simp
    · change Φ.map (collageMixed F f) ≫ eqToHom _ = eqToHom rfl ≫ Φ.map f ≫ eqToHom _
      simp
      rfl
    · exact PEmpty.elim f
    · change Ψ.map ((collageInl G).map f) = eqToHom _ ≫ Φ.map ((collageInr F).map f) ≫ eqToHom _
      rw [pushout_map_eq Φ Ψ h f]
      simp

/-- The induced functor restricts to the second given functor. -/
theorem pushoutRight_comp_pushoutDesc : pushoutRight F G ⋙ pushoutDesc Φ Ψ h = Ψ := rfl

end Desc

section Uniqueness

variable {F G}
variable {Y : Type u₁} [Category.{v₁} Y]

/-- The two inclusions are jointly epimorphic: a functor out of the composite collage is
determined by its restrictions to the collages of `F` and `G`. -/
theorem pushout_hom_ext {Θ₁ Θ₂ : CompositeCollage F G ⥤ Y}
    (hL : pushoutLeft F G ⋙ Θ₁ = pushoutLeft F G ⋙ Θ₂)
    (hR : pushoutRight F G ⋙ Θ₁ = pushoutRight F G ⋙ Θ₂) : Θ₁ = Θ₂ := by
  refine Functor.ext ?_ ?_
  · rintro (c | x)
    · exact Functor.congr_obj hL (.inl c)
    · exact Functor.congr_obj hR x
  · rintro (a | a) (b | b) f
    · exact Functor.congr_hom hL ((collageInl F).map f)
    · rcases b with d | e
      · exact Functor.congr_hom hL (collageMixed F f)
      · induction f using compObj_induction with
        | _ d m n =>
          change F.obj (op a, d) at m
          change G.obj (op d, e) at n
          have ea : Θ₁.obj (TripleCollage.left a) = Θ₂.obj (TripleCollage.left a) :=
            Functor.congr_obj hL (.inl a)
          have ed : Θ₁.obj (TripleCollage.mid d) = Θ₂.obj (TripleCollage.mid d) :=
            Functor.congr_obj hL (.inr d)
          have ee : Θ₁.obj (TripleCollage.right e) = Θ₂.obj (TripleCollage.right e) :=
            Functor.congr_obj hR (.inr e)
          have h1 : Θ₁.map (TripleCollage.homLeftMid m) =
              eqToHom ea ≫ Θ₂.map (TripleCollage.homLeftMid m) ≫ eqToHom ed.symm :=
            Functor.congr_hom hL (collageMixed F m)
          have h2 : Θ₁.map (TripleCollage.homMidRight n) =
              eqToHom ed ≫ Θ₂.map (TripleCollage.homMidRight n) ≫ eqToHom ee.symm :=
            Functor.congr_hom hR (collageMixed G n)
          have h3 : (TripleCollage.homLeftRight (compMk F G m n) :
              (TripleCollage.left a : CompositeCollage F G) ⟶ TripleCollage.right e) =
              TripleCollage.homLeftMid m ≫ TripleCollage.homMidRight n :=
            (TripleCollage.homLeftMid_comp_homMidRight m n).symm
          change Θ₁.map (TripleCollage.homLeftRight (compMk F G m n)) = eqToHom ea ≫
            Θ₂.map (TripleCollage.homLeftRight (compMk F G m n)) ≫ eqToHom ee.symm
          rw [h3, Θ₁.map_comp, Θ₂.map_comp, h1, h2]
          simp
    · exact PEmpty.elim f
    · exact Functor.congr_hom hR f

/-- The composite collage is the pushout of the two collages over the middle category: a pair of
functors that agree on the middle category extends uniquely. -/
theorem existsUnique_pushoutDesc (Φ : Collage F ⥤ Y) (Ψ : Collage G ⥤ Y)
    (h : collageInr F ⋙ Φ = collageInl G ⋙ Ψ) :
    ∃! Θ : CompositeCollage F G ⥤ Y, pushoutLeft F G ⋙ Θ = Φ ∧ pushoutRight F G ⋙ Θ = Ψ :=
  ⟨pushoutDesc Φ Ψ h,
    ⟨pushoutLeft_comp_pushoutDesc Φ Ψ h, pushoutRight_comp_pushoutDesc Φ Ψ h⟩,
    fun _ hΘ => pushout_hom_ext
      (hΘ.1.trans (pushoutLeft_comp_pushoutDesc Φ Ψ h).symm)
      (hΘ.2.trans (pushoutRight_comp_pushoutDesc Φ Ψ h).symm)⟩

end Uniqueness

end Pushout

section Outer

variable {C : Type v} {D : Type u} {E : Type w} [Category.{u} C] [Category.{u} D] [Category.{u} E]
variable (F : Correspondence C D) (G : Correspondence D E) (H : Correspondence C E)
variable (α : Correspondence.comp F G ⟶ H)

/-- The collage of `H` inside the triple collage, on the objects of the first and last
categories. -/
def outerInclusion : Collage H ⥤ TripleCollage F G H α where
  obj := fun x => match x with
    | .inl c => .inl c
    | .inr e => .inr (.inr e)
  map := by
    rintro (a | a) (b | b) f
    · exact f
    · exact f
    · exact f
    · exact f
  map_id := by rintro (a | a) <;> rfl
  map_comp := by
    rintro (a | a) (b | b) (c | c) f g
    all_goals try exact PEmpty.elim f
    all_goals try exact PEmpty.elim g
    all_goals try rfl
    · change leftAction H f g = leftAction H f (rightAction H g (𝟙 c))
      rw [rightAction_id]
    · change rightAction H f g = leftAction H (𝟙 a) (rightAction H f g)
      rw [leftAction_id]

/-- The inclusion of the collage of `H` is fully faithful. -/
def outerInclusionFullyFaithful : (outerInclusion F G H α).FullyFaithful where
  preimage := by
    rintro (a | a) (b | b) f
    · exact f
    · exact f
    · exact f
    · exact f
  map_preimage := by rintro (a | a) (b | b) f <;> rfl
  preimage_map := by rintro (a | a) (b | b) f <;> rfl

/-- The objects of the triple collage outside the middle layer. -/
abbrev outerProp : ObjectProperty (TripleCollage F G H α) := fun x => tripleIndex x ≠ 1

theorem outerProp_outerInclusion (x : Collage H) :
    outerProp F G H α ((outerInclusion F G H α).obj x) := by
  rcases x with c | e
  · exact (by decide : (0 : Fin 3) ≠ 1)
  · exact (by decide : (2 : Fin 3) ≠ 1)

/-- The inclusion of the collage of `H`, with values in the full subcategory obtained by
discarding the objects of the middle category. -/
def outerLift : Collage H ⥤ (outerProp F G H α).FullSubcategory :=
  ObjectProperty.lift _ (outerInclusion F G H α) (outerProp_outerInclusion F G H α)

/-- Discarding the objects of the middle category from the triple collage leaves the collage of
`H`. For `H = G ∘ F` and `α = 𝟙` this is the description of `C ⋆_{G ∘ F} C''` in HTT §2.3.1. -/
noncomputable def outerEquivalence : Collage H ≌ (outerProp F G H α).FullSubcategory := by
  let h : (outerLift F G H α).FullyFaithful :=
    { preimage := fun f => (outerInclusionFullyFaithful F G H α).preimage f.hom
      map_preimage := fun f => by
        ext
        exact (outerInclusionFullyFaithful F G H α).map_preimage f.hom
      preimage_map := fun f => (outerInclusionFullyFaithful F G H α).preimage_map f }
  letI := h.full
  letI := h.faithful
  letI : (outerLift F G H α).EssSurj := ⟨by
    rintro ⟨a | a | a, hx⟩
    · exact ⟨.inl a, ⟨Iso.refl _⟩⟩
    · exact absurd rfl hx
    · exact ⟨.inr a, ⟨Iso.refl _⟩⟩⟩
  letI : (outerLift F G H α).IsEquivalence := {}
  exact (outerLift F G H α).asEquivalence

/-- The collage of `G ∘ F` is the pushout of the collages of `F` and `G` with the objects of the
middle category discarded. -/
noncomputable abbrev compositeOuterEquivalence (F : Correspondence C D) (G : Correspondence D E) :
    Collage (Correspondence.comp F G) ≌
      (outerProp F G (Correspondence.comp F G) (𝟙 _)).FullSubcategory :=
  outerEquivalence F G (Correspondence.comp F G) (𝟙 _)

end Outer

end HigherToposTheory.OrdinaryCorrespondence
