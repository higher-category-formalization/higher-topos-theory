module

public import HigherToposTheory.Chapter5.AdjunctionUnitComparison
public import Mathlib.AlgebraicTopology.SimplicialSet.HoFunctorMonoidal

import all HigherToposTheory.Chapter5.AdjunctionUnitComparison

/-!
# The exchange law and triangle identities in the homotopy category of functors

Whiskering in `ho Fun(K, Y)` (`natTransWhiskerRight`, `natTransWhiskerLeft`) satisfies the laws
of a 2-category. Let `α : a ⟶ a'` be a morphism of `ho Fun(K, Y)` and let `β : k ⟶ k'` be a
morphism of `ho Fun(Y, Z)`. The **exchange law** `natTransWhisker_exchange` states that the
square
```
  a ≫ k  --(α ∘ k)-->  a' ≫ k
    |                     |
  (a ∘ β)              (a' ∘ β)
    v                     v
  a ≫ k' --(α ∘ k')--> a' ≫ k'
```
commutes in `ho Fun(K, Z)`. The proof needs no quasicategory hypotheses. Composition
`Fun(K, Y) × Fun(Y, Z) ⟶ Fun(K, Z)` induces a functor of two variables on homotopy categories,
through Mathlib's functor `SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse` to the
homotopy category of a product. Its partial functors are the two whiskerings, so the exchange
law is the naturality of this functor in its first variable.

Whiskering by an identity is the identity, and whiskering by a composite is the iterated
whiskering, on both sides (`natTransWhiskerRight_id_functor`, `natTransWhiskerRight_comp_functor`,
`natTransWhiskerLeft_id_functor`, `natTransWhiskerLeft_comp_functor`). Left and right
whiskering commute (`natTransWhiskerRight_natTransWhiskerLeft`).

Let `η` be a unit transformation for `f : C ⟶ D` and `g : D ⟶ C`
([HTT Definition 5.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=360)). The mate
bijection `AdjunctionUnitTransformation.IsUnit.bijective_natTransWhiskerRight`, applied to the
pair `(g, 𝟙 D)`, gives a counit `ε : g ≫ f ⟶ 𝟙 D` in `ho Fun(D, D)`
(`AdjunctionUnitTransformation.IsUnit.counit`). It is the unique morphism satisfying the
triangle identity `(g ∘ η) ≫ (ε ∘ g) = 𝟙` (`AdjunctionUnitTransformation.IsUnit.right_triangle`,
`AdjunctionUnitTransformation.IsUnit.eq_counit`). The exchange law gives the other triangle
identity `(η ∘ f) ≫ (f ∘ ε) = 𝟙` (`AdjunctionUnitTransformation.IsUnit.left_triangle`).
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open SimplicialObject.Truncated SimplexCategory.Truncated
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Functors of two variables on homotopy categories -/

section Pairing

variable {X W V : SSet.{u}}

/-- Classes of edges of a 2-truncated simplicial set with the same underlying simplex agree up
to the identifications of their endpoints. -/
private theorem truncated_eqToHom_homMk_eqToHom {T : SSet.Truncated.{u} 2} {a b a' b' : T _⦋0⦌₂}
    (e : SSet.Truncated.Edge a b) (e' : SSet.Truncated.Edge a' b') (h : e.edge = e'.edge)
    (ha : SSet.Truncated.HomotopyCategory.mk a' = SSet.Truncated.HomotopyCategory.mk a)
    (hb : SSet.Truncated.HomotopyCategory.mk b = SSet.Truncated.HomotopyCategory.mk b') :
    eqToHom ha ≫ SSet.Truncated.HomotopyCategory.homMk e ≫ eqToHom hb =
      SSet.Truncated.HomotopyCategory.homMk e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg _ h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg _ h).trans e'.tgt_eq)
  obtain rfl : e = e' := by cases e; cases e'; cases h; rfl
  simp

/-- The functor of two variables on homotopy categories induced by `c : X ⊗ W ⟶ V`. -/
private def pairing (c : X ⊗ W ⟶ V) :
    X.HomotopyCategory ⥤ W.HomotopyCategory ⥤ V.HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.BinaryProduct.curriedInverse ((truncation 2).obj X)
      ((truncation 2).obj W) ⋙
    (Functor.whiskeringRight _ _ _).obj (mapHomotopyCategory c)

/-- If `c` restricts to `r` along a point `p` of `W`, then the partial functor of `pairing c` at
`p` is induced by `r`. -/
private theorem pairing_flip_obj (c : X ⊗ W ⟶ V) (p : 𝟙_ SSet.{u} ⟶ W) (r : X ⟶ V)
    (h : X ◁ p ≫ c = (ρ_ X).hom ≫ r) :
    (pairing c).flip.obj (HomotopyCategory.mk (p.app _ PUnit.unit)) = mapHomotopyCategory r := by
  have hpt (n : SimplexCategoryᵒᵖ) (x : X.obj n) : c.app n (x, p.app n PUnit.unit) = r.app n x :=
    congrArg (fun φ ↦ φ.app n (x, PUnit.unit)) h
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun x ↦ ?_) (fun x y e ↦ ?_)
  · exact congrArg SSet.Truncated.HomotopyCategory.mk (hpt _ x)
  · let E := SSet.Truncated.Edge.map (X := (truncation 2).obj (X ⊗ W))
      (e.tensor (SSet.Truncated.Edge.id (X := (truncation 2).obj W) (p.app _ PUnit.unit)))
      ((truncation 2).map c)
    change SSet.Truncated.HomotopyCategory.homMk E = _
    refine (truncated_eqToHom_homMk_eqToHom (e.map ((truncation 2).map r)) E ?_ _ _).symm
    change r.app _ e.edge = c.app _ (e.edge, W.map _ (p.app _ PUnit.unit))
    rw [← hpt]
    congr 2
    exact NatTrans.naturality_apply p _ PUnit.unit

/-- If `c` restricts to `r` along a point `p` of `X`, then the partial functor of `pairing c` at
`p` is induced by `r`. -/
private theorem pairing_obj (c : X ⊗ W ⟶ V) (p : 𝟙_ SSet.{u} ⟶ X) (r : W ⟶ V)
    (h : p ▷ W ≫ c = (λ_ W).hom ≫ r) :
    (pairing c).obj (HomotopyCategory.mk (p.app _ PUnit.unit)) = mapHomotopyCategory r := by
  have hpt (n : SimplexCategoryᵒᵖ) (w : W.obj n) : c.app n (p.app n PUnit.unit, w) = r.app n w :=
    congrArg (fun φ ↦ φ.app n (PUnit.unit, w)) h
  refine SSet.Truncated.HomotopyCategory.functor_ext (fun x ↦ ?_) (fun x y e ↦ ?_)
  · exact congrArg SSet.Truncated.HomotopyCategory.mk (hpt _ x)
  · let E := SSet.Truncated.Edge.map (X := (truncation 2).obj (X ⊗ W))
      ((SSet.Truncated.Edge.id (X := (truncation 2).obj X) (p.app _ PUnit.unit)).tensor e)
      ((truncation 2).map c)
    change SSet.Truncated.HomotopyCategory.homMk E = _
    refine (truncated_eqToHom_homMk_eqToHom (e.map ((truncation 2).map r)) E ?_ _ _).symm
    change r.app _ e.edge = c.app _ (X.map _ (p.app _ PUnit.unit), e.edge)
    rw [← hpt]
    congr 2
    exact NatTrans.naturality_apply p _ PUnit.unit

private theorem mapHomotopyCategory_id_eq (X : SSet.{u}) :
    mapHomotopyCategory (𝟙 X) = 𝟭 _ :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_id X)

private theorem mapHomotopyCategory_comp_eq {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

end Pairing

/-! ### The exchange law and compatibility of whiskerings -/

section Whiskering

variable {K L M Y Z W : SSet.{u}}

/-- **The exchange law in the homotopy category of functors.** For `α : a ⟶ a'` in
`ho Fun(K, Y)` and `β : k ⟶ k'` in `ho Fun(Y, Z)`, the two composites `a ≫ k ⟶ a' ≫ k'` agree:
`(α ∘ k) ≫ (a' ∘ β) = (a ∘ β) ≫ (α ∘ k')`. The equations identify the composites with given
functors. -/
theorem natTransWhisker_exchange {a a' : K ⟶ Y} {k k' : Y ⟶ Z} {s m₁ m₂ t : K ⟶ Z}
    (hs : a ≫ k = s) (h₁ : a' ≫ k = m₁) (h₂ : a ≫ k' = m₂) (ht : a' ≫ k' = t)
    (α : functorHomotopyObj a ⟶ functorHomotopyObj a')
    (β : functorHomotopyObj k ⟶ functorHomotopyObj k') :
    natTransWhiskerRight k hs h₁ α ≫ natTransWhiskerLeft a' h₁ ht β =
      natTransWhiskerLeft a hs h₂ β ≫ natTransWhiskerRight k' h₂ ht α := by
  subst hs h₁ h₂ ht
  let c := MonoidalClosed.comp K Y Z
  have hR (k : Y ⟶ Z) : (pairing c).flip.obj (functorHomotopyObj k) =
      mapHomotopyCategory ((ihom K).map k) :=
    pairing_flip_obj c (curry' k) _ (whiskerLeft_curry'_comp k)
  have hL (a : K ⟶ Y) : (pairing c).obj (functorHomotopyObj a) =
      mapHomotopyCategory ((pre a).app Z) :=
    pairing_obj c (curry' a) _ (curry'_whiskerRight_comp a)
  simp only [natTransWhiskerRight, natTransWhiskerLeft]
  rw [Functor.congr_hom (hR k).symm α, Functor.congr_hom (hR k').symm α,
    Functor.congr_hom (hL a).symm β, Functor.congr_hom (hL a').symm β]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
    Functor.flip_obj_map]
  rw [NatTrans.naturality_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering on the right by the identity is the identity. -/
theorem natTransWhiskerRight_id_functor {f g : K ⟶ Y} (hf : f ≫ 𝟙 Y = f) (hg : g ≫ 𝟙 Y = g)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    natTransWhiskerRight (𝟙 Y) hf hg φ = φ := by
  have h : mapHomotopyCategory ((ihom K).map (𝟙 Y)) = 𝟭 _ := by
    rw [CategoryTheory.Functor.map_id, mapHomotopyCategory_id_eq]
  simp [natTransWhiskerRight, Functor.congr_hom h φ]

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering on the right by a composite `k ≫ l` is whiskering by `k` and then by `l`. -/
theorem natTransWhiskerRight_comp_functor (k : Y ⟶ Z) (l : Z ⟶ W) {f g : K ⟶ Y}
    {f₁ g₁ : K ⟶ Z} {f₂ g₂ : K ⟶ W} (hf₁ : f ≫ k = f₁) (hg₁ : g ≫ k = g₁)
    (hf₂ : f₁ ≫ l = f₂) (hg₂ : g₁ ≫ l = g₂) (hf : f ≫ k ≫ l = f₂) (hg : g ≫ k ≫ l = g₂)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    natTransWhiskerRight (k ≫ l) hf hg φ =
      natTransWhiskerRight l hf₂ hg₂ (natTransWhiskerRight k hf₁ hg₁ φ) := by
  subst hf₁ hg₁ hf₂ hg₂
  have h : mapHomotopyCategory ((ihom K).map (k ≫ l)) =
      mapHomotopyCategory ((ihom K).map k) ⋙ mapHomotopyCategory ((ihom K).map l) := by
    rw [CategoryTheory.Functor.map_comp, mapHomotopyCategory_comp_eq]
  simp [natTransWhiskerRight, Functor.congr_hom h φ]

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering on the left by the identity is the identity. -/
theorem natTransWhiskerLeft_id_functor {f g : K ⟶ Y} (hf : 𝟙 K ≫ f = f) (hg : 𝟙 K ≫ g = g)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    natTransWhiskerLeft (𝟙 K) hf hg φ = φ := by
  have h : mapHomotopyCategory ((pre (𝟙 K)).app Y) = 𝟭 _ := by
    rw [pre_id, NatTrans.id_app, mapHomotopyCategory_id_eq]
  simp [natTransWhiskerLeft, Functor.congr_hom h φ]

set_option backward.isDefEq.respectTransparency false in
/-- Whiskering on the left by a composite `j ≫ k` is whiskering by `k` and then by `j`. -/
theorem natTransWhiskerLeft_comp_functor (j : M ⟶ L) (k : L ⟶ K) {f g : K ⟶ Y}
    {f₁ g₁ : L ⟶ Y} {f₂ g₂ : M ⟶ Y} (hf₁ : k ≫ f = f₁) (hg₁ : k ≫ g = g₁)
    (hf₂ : j ≫ f₁ = f₂) (hg₂ : j ≫ g₁ = g₂) (hf : (j ≫ k) ≫ f = f₂) (hg : (j ≫ k) ≫ g = g₂)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    natTransWhiskerLeft (j ≫ k) hf hg φ =
      natTransWhiskerLeft j hf₂ hg₂ (natTransWhiskerLeft k hf₁ hg₁ φ) := by
  subst hf₁ hg₁ hf₂ hg₂
  have h : mapHomotopyCategory ((pre (j ≫ k)).app Y) =
      mapHomotopyCategory ((pre k).app Y) ⋙ mapHomotopyCategory ((pre j).app Y) := by
    rw [pre_map, NatTrans.comp_app, mapHomotopyCategory_comp_eq]
  simp [natTransWhiskerLeft, Functor.congr_hom h φ]

set_option backward.isDefEq.respectTransparency false in
/-- **Left and right whiskering commute.** For `j : L ⟶ K` and `l : Y ⟶ Z`, restricting a
morphism of `ho Fun(K, Y)` along `j` and then composing with `l` is composing with `l` and then
restricting along `j`. -/
theorem natTransWhiskerRight_natTransWhiskerLeft (j : L ⟶ K) (l : Y ⟶ Z) {f g : K ⟶ Y}
    {f₁ g₁ : L ⟶ Y} {f₂ g₂ : K ⟶ Z} {f₃ g₃ : L ⟶ Z} (hf₁ : j ≫ f = f₁) (hg₁ : j ≫ g = g₁)
    (hf₂ : f ≫ l = f₂) (hg₂ : g ≫ l = g₂) (hf₃ : f₁ ≫ l = f₃) (hg₃ : g₁ ≫ l = g₃)
    (hf₃' : j ≫ f₂ = f₃) (hg₃' : j ≫ g₂ = g₃)
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    natTransWhiskerRight l hf₃ hg₃ (natTransWhiskerLeft j hf₁ hg₁ φ) =
      natTransWhiskerLeft j hf₃' hg₃' (natTransWhiskerRight l hf₂ hg₂ φ) := by
  subst hf₁ hg₁ hf₂ hg₂ hf₃
  have h : mapHomotopyCategory ((pre j).app Y) ⋙ mapHomotopyCategory ((ihom L).map l) =
      mapHomotopyCategory ((ihom K).map l) ⋙ mapHomotopyCategory ((pre j).app Z) := by
    rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq, (pre j).naturality]
  have h' := Functor.congr_hom h φ
  simp only [Functor.comp_map] at h'
  simp [natTransWhiskerRight, natTransWhiskerLeft, h']

/-- Transformations with the same class have homotopic components: evaluation at a vertex `x`
is a functor `ho Fun(K, Y) ⥤ ho Y`. -/
theorem homMk_homEdge_eq_of_natTransHom_eq {f g : K ⟶ Y} {H H' : SSet.Homotopy f g}
    (h : natTransHom H = natTransHom H') (x : K _⦋0⦌) :
    homMk (SliceClassification.homEdge H x) = homMk (SliceClassification.homEdge H' x) := by
  let ev := LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation K Y x
  have he (H : SSet.Homotopy f g) :
      ((natTransEdge H).map ev).edge = (SliceClassification.homEdge H x).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry H.h)) ≫ evalAtVertex x Y = _
    rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
  have hp : HomotopyCategory.mk (f.app _ x) =
      HomotopyCategory.mk (ev.app _ (SSet.functionSpaceVertexEquiv K Y f)) :=
    congrArg HomotopyCategory.mk (((natTransEdge H).map ev).src_eq.symm.trans
      ((congrArg (Y.δ 1) (he H)).trans (SliceClassification.homEdge H x).src_eq)).symm
  have hq : HomotopyCategory.mk (ev.app _ (SSet.functionSpaceVertexEquiv K Y g)) =
      HomotopyCategory.mk (g.app _ x) :=
    congrArg HomotopyCategory.mk (((natTransEdge H).map ev).tgt_eq.symm.trans
      ((congrArg (Y.δ 0) (he H)).trans (SliceClassification.homEdge H x).tgt_eq))
  have key (H₀ : SSet.Homotopy f g) : eqToHom hp ≫ homMk ((natTransEdge H₀).map ev) ≫
      eqToHom hq = homMk (SliceClassification.homEdge H₀ x) :=
    eqToHom_homMk_eqToHom _ _ (he H₀) hp hq
  have hmap (H₀ : SSet.Homotopy f g) :
      homMk ((natTransEdge H₀).map ev) = (mapHomotopyCategory ev).map (natTransHom H₀) :=
    (mapHomotopyCategory_map_homMk ev (natTransEdge H₀)).symm
  rw [← key H, ← key H', hmap H, hmap H', h]

end Whiskering

/-! ### Counits and triangle identities -/

section Triangle

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- The restriction of `η` along `g`, a transformation from `g` to `(g ≫ f) ≫ g`. -/
private def restrictRight (η : AdjunctionUnitTransformation f g) :
    SSet.Homotopy g ((g ≫ f) ≫ g) :=
  LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (g ▷ Δ[1] ≫ η.h)
    ((SliceClassification.homotopyPrecomp g η).h₀.trans (Category.comp_id g))
    ((SliceClassification.homotopyPrecomp g η).h₁.trans (Category.assoc g f g).symm)

/-- The triangle identity for `g`, in terms of the restricted unit. -/
private theorem right_triangle_iff (η : AdjunctionUnitTransformation f g)
    (ε : functorHomotopyObj (g ≫ f) ⟶ functorHomotopyObj (𝟙 D)) :
    natTransWhiskerLeft g (Category.comp_id g) (Category.assoc g f g).symm (natTransHom η) ≫
        natTransWhiskerRight g rfl (Category.id_comp g) ε = 𝟙 _ ↔
      natTransHom (restrictRight η) ≫ natTransWhiskerRight g rfl rfl ε =
        eqToHom (congrArg functorHomotopyObj (Category.id_comp g).symm) := by
  have h₁ : natTransWhiskerLeft g (Category.comp_id g) (Category.assoc g f g).symm
      (natTransHom η) = natTransHom (restrictRight η) :=
    natTransWhiskerLeft_natTransHom g _ _ η _ rfl
  have h₂ : natTransWhiskerRight g rfl (Category.id_comp g) ε =
      natTransWhiskerRight g rfl rfl ε ≫
        eqToHom (congrArg functorHomotopyObj (Category.id_comp g)) := by
    simp [natTransWhiskerRight]
  constructor
  · intro h
    rw [h₁, h₂, ← Category.assoc] at h
    simpa using congrArg (· ≫ eqToHom (congrArg functorHomotopyObj (Category.id_comp g).symm)) h
  · intro h
    rw [h₁, h₂, ← Category.assoc, h, eqToHom_trans, eqToHom_refl]

variable [C.Quasicategory] [D.Quasicategory]

/-- **The counit of a unit transformation.** Let `η` be a unit for `f` and `g`. The counit
`ε : g ≫ f ⟶ 𝟙 D` in `ho Fun(D, D)` is the morphism corresponding to the identity of `g` under
the mate bijection `φ ↦ (g ∘ η) ≫ (φ ∘ g)`. -/
def AdjunctionUnitTransformation.IsUnit.counit {η : AdjunctionUnitTransformation f g}
    (hη : η.IsUnit) : functorHomotopyObj (g ≫ f) ⟶ functorHomotopyObj (𝟙 D) :=
  ((hη.bijective_natTransWhiskerRight g rfl (𝟙 D) (restrictRight η) rfl).2
    (eqToHom (congrArg functorHomotopyObj (Category.id_comp g).symm))).choose

/-- **The triangle identity for the right adjoint.** `(g ∘ η) ≫ (ε ∘ g) = 𝟙 g` in
`ho Fun(D, C)`. -/
theorem AdjunctionUnitTransformation.IsUnit.right_triangle
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) :
    natTransWhiskerLeft g (Category.comp_id g) (Category.assoc g f g).symm (natTransHom η) ≫
      natTransWhiskerRight g rfl (Category.id_comp g) hη.counit = 𝟙 _ :=
  (right_triangle_iff η hη.counit).2
    ((hη.bijective_natTransWhiskerRight g rfl (𝟙 D) (restrictRight η) rfl).2
      (eqToHom (congrArg functorHomotopyObj (Category.id_comp g).symm))).choose_spec

/-- **The counit is unique.** The counit is the only morphism `g ≫ f ⟶ 𝟙 D` of `ho Fun(D, D)`
that satisfies the triangle identity for `g`. -/
theorem AdjunctionUnitTransformation.IsUnit.eq_counit {η : AdjunctionUnitTransformation f g}
    (hη : η.IsUnit) {ε : functorHomotopyObj (g ≫ f) ⟶ functorHomotopyObj (𝟙 D)}
    (hε : natTransWhiskerLeft g (Category.comp_id g) (Category.assoc g f g).symm
        (natTransHom η) ≫ natTransWhiskerRight g rfl (Category.id_comp g) ε = 𝟙 _) :
    ε = hη.counit :=
  (hη.bijective_natTransWhiskerRight g rfl (𝟙 D) (restrictRight η) rfl).1
    (((right_triangle_iff η ε).1 hε).trans ((right_triangle_iff η hη.counit).1
      hη.right_triangle).symm)

/-- **The triangle identity for the left adjoint.** `(η ∘ f) ≫ (f ∘ ε) = 𝟙 f` in
`ho Fun(C, D)`. By the mate bijection for `(𝟙 C, f)` it suffices to check this after applying
`φ ↦ η ≫ (φ ∘ g)`. The exchange law for `η` with itself and the triangle identity for `g`
reduce the result to `η`. -/
theorem AdjunctionUnitTransformation.IsUnit.left_triangle
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) :
    natTransWhiskerRight f (Category.id_comp f) (Category.assoc f g f) (natTransHom η) ≫
      natTransWhiskerLeft f rfl (Category.comp_id f) hη.counit = 𝟙 _ := by
  refine (hη.bijective_natTransWhiskerRight (𝟙 C) (Category.id_comp f) f η (by simp)).1 ?_
  beta_reduce
  rw [natTransWhiskerRight_id, Category.comp_id, natTransWhiskerRight_comp g rfl rfl rfl]
  -- Whiskering by `f` and then by `g` is whiskering by `f ≫ g`.
  rw [← natTransWhiskerRight_comp_functor f g (Category.id_comp f) (Category.assoc f g f) rfl rfl
    (Category.id_comp _) (by simp)]
  -- The exchange law for `η` with itself.
  have hex := natTransWhisker_exchange (a := 𝟙 C) (a' := f ≫ g) (k := 𝟙 C) (k' := f ≫ g)
    (Category.id_comp (𝟙 C)) (Category.comp_id (f ≫ g)) (Category.id_comp (f ≫ g))
    (by simp : (f ≫ g) ≫ f ≫ g = (f ≫ g ≫ f) ≫ g) (natTransHom η) (natTransHom η)
  rw [natTransWhiskerRight_id_functor, natTransWhiskerLeft_id_functor] at hex
  rw [← reassoc_of% hex]
  -- Split the restriction along `f ≫ g`, and move the counit inside the restriction along `f`.
  rw [natTransWhiskerLeft_comp_functor f g (Category.comp_id g) (Category.assoc g f g).symm rfl
    (by simp) (Category.comp_id _) (by simp)]
  rw [natTransWhiskerRight_natTransWhiskerLeft f g rfl (Category.comp_id f) rfl
    (Category.id_comp g) rfl rfl (by simp) rfl]
  rw [← natTransWhiskerLeft_comp, hη.right_triangle, natTransWhiskerLeft_id, Category.comp_id]

end Triangle

end

end HigherToposTheory
