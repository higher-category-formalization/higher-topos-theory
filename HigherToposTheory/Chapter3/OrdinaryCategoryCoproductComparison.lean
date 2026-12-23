module

public import HigherToposTheory.Chapter3.DiscreteEnrichmentColimits
public import Mathlib.CategoryTheory.Sigma.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.MorphismProperty.Limits
import all Mathlib.CategoryTheory.Category.Cat

public section

open CategoryTheory Limits MorphismProperty

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {I : Type u}

private abbrev catUnion (A : I → Cat.{u, u}) : Cat.{u, u} :=
  Cat.of (Σ i, A i)

private theorem catUnion_hom_ext {A : I → Cat.{u, u}} {B : Cat.{u, u}}
    {f g : catUnion A ⟶ B}
    (h : ∀ i, (CategoryTheory.Sigma.incl (C := fun i ↦ (A i : Type u)) i).toCatHom ≫ f =
      (CategoryTheory.Sigma.incl (C := fun i ↦ (A i : Type u)) i).toCatHom ≫ g) : f = g := by
  apply Cat.ext
  have h' i := congrArg Cat.Hom.toFunctor (h i)
  refine CategoryTheory.Functor.ext (fun ⟨i, a⟩ ↦ Functor.congr_obj (h' i) a) ?_
  rintro ⟨i, a⟩ ⟨_, b⟩ ⟨f⟩
  exact Functor.congr_hom (h' i) f

/-- The coproduct in ordinary categories is the literal disjoint union. -/
private abbrev catUnionCofan (A : I → Cat.{u, u}) : Cofan A :=
  Cofan.mk (catUnion A) (fun i ↦ (CategoryTheory.Sigma.incl (C := fun i ↦ (A i : Type u)) i).toCatHom)

private def catUnionIsColimit (A : I → Cat.{u, u}) : IsColimit (catUnionCofan A) :=
  Cofan.IsColimit.mk _ (fun s ↦ (CategoryTheory.Sigma.desc (fun i ↦ (s.inj i).toFunctor)).toCatHom)
    (fun _ _ ↦ rfl) (fun _ _ h ↦ catUnion_hom_ext
      (fun i ↦ (h i).trans (rfl : _ = _)))

/-- The original map of disjoint unions acts on each indexed component. -/
@[expose] def catUnionMap {A B : I → Cat.{u, u}} (f : ∀ i, A i ⟶ B i) :
    Cat.of (Σ i, A i) ⟶ Cat.of (Σ i, B i) :=
  (CategoryTheory.Sigma.desc (fun i ↦ (f i).toFunctor ⋙ CategoryTheory.Sigma.incl (C := fun i ↦ (B i : Type u)) i)).toCatHom

private theorem catUnionMap_naturality {A B : I → Cat.{u, u}} (f : ∀ i, A i ⟶ B i) (i : I) :
    (catUnionCofan A).inj i ≫ catUnionMap f = f i ≫ (catUnionCofan B).inj i := by
  rfl

/-- Componentwise ordinary isomorphisms give an isomorphism of the
original disjoint unions. -/
def catUnionIso {A B : I → Cat.{u, u}} (e : ∀ i, A i ≅ B i) :
    Cat.of (Σ i, A i) ≅ Cat.of (Σ i, B i) where
  hom := catUnionMap (fun i ↦ (e i).hom)
  inv := catUnionMap (fun i ↦ (e i).inv)
  hom_inv_id := by
    apply catUnion_hom_ext
    intro i
    change (catUnionCofan A).inj i ≫ catUnionMap _ ≫ catUnionMap _ =
      (catUnionCofan A).inj i ≫ 𝟙 _
    rw [← Category.assoc, catUnionMap_naturality, Category.assoc, catUnionMap_naturality,
      ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Category.comp_id]
  inv_hom_id := by
    apply catUnion_hom_ext
    intro i
    change (catUnionCofan B).inj i ≫ catUnionMap _ ≫ catUnionMap _ =
      (catUnionCofan B).inj i ≫ 𝟙 _
    rw [← Category.assoc, catUnionMap_naturality, Category.assoc, catUnionMap_naturality,
      ← Category.assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- The disjoint union of the literal pushout squares is a pushout of
the original disjoint unions. -/
theorem isPushout_catUnionMap {A B C D : I → Cat.{u, u}}
    {f : ∀ i, A i ⟶ B i} {g : ∀ i, A i ⟶ C i} {l : ∀ i, B i ⟶ D i} {r : ∀ i, C i ⟶ D i}
    (h : ∀ i, IsPushout (f i) (g i) (l i) (r i)) :
    IsPushout (catUnionMap f) (catUnionMap g) (catUnionMap l) (catUnionMap r) := by
  let CA := catUnionCofan A
  let CB := catUnionCofan B
  let CC := catUnionCofan C
  let CD := catUnionCofan D
  let HA := catUnionIsColimit A
  let HB := catUnionIsColimit B
  let HC := catUnionIsColimit C
  let HD := catUnionIsColimit D
  refine ⟨⟨HA.hom_ext (fun ⟨i⟩ ↦ ?_)⟩, ⟨PushoutCocone.isColimitAux' _ (fun s ↦ ?_)⟩⟩
  · change CA.inj i ≫ catUnionMap f ≫ catUnionMap l = CA.inj i ≫ catUnionMap g ≫ catUnionMap r
    rw [← Category.assoc, catUnionMap_naturality, Category.assoc, catUnionMap_naturality,
        ← Category.assoc, (h i).w, Category.assoc, ← catUnionMap_naturality r,
        ← Category.assoc, ← catUnionMap_naturality g, Category.assoc]
  · let m (i : I) := (h i).desc (CB.inj i ≫ s.inl) (CC.inj i ≫ s.inr) (by
      change f i ≫ (catUnionCofan B).inj i ≫ s.inl = g i ≫ (catUnionCofan C).inj i ≫ s.inr
      rw [← Category.assoc, ← catUnionMap_naturality f, Category.assoc, s.condition,
        ← Category.assoc, catUnionMap_naturality g, Category.assoc])
    let k := HD.desc (Cofan.mk s.pt m)
    have hk (i : I) : CD.inj i ≫ k = m i := HD.fac _ (Discrete.mk i)
    refine ⟨k, HB.hom_ext (fun ⟨i⟩ ↦ ?_), HC.hom_ext (fun ⟨i⟩ ↦ ?_), ?_⟩
    · change CB.inj i ≫ catUnionMap l ≫ k = CB.inj i ≫ s.inl
      rw [← Category.assoc, catUnionMap_naturality, Category.assoc, hk]
      exact (h i).inl_desc _ _ _
    · change CC.inj i ≫ catUnionMap r ≫ k = CC.inj i ≫ s.inr
      rw [← Category.assoc, catUnionMap_naturality, Category.assoc, hk]
      exact (h i).inr_desc _ _ _
    · intro q ql qr
      apply HD.hom_ext
      rintro ⟨i⟩
      change CD.inj i ≫ q = CD.inj i ≫ k
      rw [hk]
      apply (h i).hom_ext
      · change catUnionMap l ≫ q = s.inl at ql
        rw [← Category.assoc, ← catUnionMap_naturality l, Category.assoc, ql, (h i).inl_desc]
      · change catUnionMap r ≫ q = s.inr at qr
        rw [← Category.assoc, ← catUnionMap_naturality r, Category.assoc, qr, (h i).inr_desc]

/-- Discrete enrichment sends original componentwise morphism properties
that are stable under coproducts to the same property on the disjoint union. -/
theorem discreteSimplicialMap_catUnionMap_mem {A B : I → Cat.{u, u}} (f : ∀ i, A i ⟶ B i)
    (W : MorphismProperty SmallSimplicialCategory.{u})
    [IsStableUnderColimitsOfShape W (Discrete I)] (hf : ∀ i, W (discreteSimplicialMap (f i))) :
    W (discreteSimplicialMap (catUnionMap f)) := by
  let E := discreteSimplicialEnrichment.{u}
  let K := Discrete.functor A ⋙ E
  let L := Discrete.functor B ⋙ E
  let p : K ⟶ L := Functor.whiskerRight (Discrete.natTrans (fun i ↦ f i.as)) E
  let c := E.mapCocone (catUnionCofan A)
  let c' := E.mapCocone (catUnionCofan B)
  refine IsStableUnderColimitsOfShape.condition (W := W) K L c c'
    (isColimitOfPreserves E (catUnionIsColimit A)) (isColimitOfPreserves E (catUnionIsColimit B))
    p (fun ⟨i⟩ ↦ hf i) (E.map (catUnionMap f)) (fun ⟨i⟩ ↦ ?_)
  change E.map ((catUnionCofan A).inj i) ≫ E.map (catUnionMap f) =
    E.map (f i) ≫ E.map ((catUnionCofan B).inj i)
  rw [← E.map_comp, ← E.map_comp, catUnionMap_naturality]

end

end HigherToposTheory
