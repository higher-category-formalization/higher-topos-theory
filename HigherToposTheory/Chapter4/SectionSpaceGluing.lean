/-
`sectionSpaceRestrictTo` follows the definition of `sectionSpaceRestriction` in
LeanFormalizations/Quasicategories/SectionSpaceRestriction.lean, `sectionSpace_hom_ext` is the
private lemma of the same name in LeanFormalizations/Quasicategories/CofinalComposition.lean, and
the proof of `isPullback_sectionSpaceRestrictTo_of_isPushout` follows the proof of
`isPullback_pre_of_isPushout` in LeanFormalizations/Quasicategories/InternalHomPushout.lean, all
at 196e5d653bad65d020346d2adf1568ccaca0bd6b.
Copyright (c) 2026 The lean-formalizations contributors.
Used under Apache-2.0, see LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import LeanFormalizations.Quasicategories.Cofinality
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.KanProductComparison
import LeanFormalizations.Quasicategories.CofinalComposition
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationsKanBase
import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.TriangleSectionFamilies
import Mathlib.CategoryTheory.Monoidal.Closed.Braided

/-!
# Gluing section spaces of right fibrations

For `p : X ⟶ Y` and a shape `g : T ⟶ Y` over `Y`, the simplicial set of sections
`Map_Y(T, X)` is the actual fiber `sectionSpace p g` of `X^T ⟶ Y^T` over `g`, as in
[HTT Remark 4.1.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=241)
(April 9, 2017, printed p. 223, PDF p. 241). Restriction along a map `k : A ⟶ T` of shapes is
`sectionSpaceRestriction k p g`. We record that `Map_Y(-, X)` turns colimits of shapes over `Y`
into limits, and that for a right fibration `p` the comparison of two such limits is a homotopy
equivalence when it is one on the pieces.

* `sectionSpaceRestrictTo p k h` is restriction along `k` with an explicit identification
  `h : k ≫ g = g'` of the restricted base diagram. It avoids casts between `sectionSpace p g'` and
  `sectionSpace p (k ≫ g)`.
* `fibration_sectionSpaceRestriction`: for a right fibration `p` and a monomorphism `k`,
  restriction is a Kan fibration. It is a pullback of the internal-hom comparison
  (`isPullback_sectionSpaceRestriction`), which is a right fibration, and its target is a Kan
  complex.
* `isLimitSectionSpaceCone`: for a colimit cocone `c` of shapes, `Map_Y(c.pt, X)` is the limit
  of the diagram `sectionSpaceDiagram c p g` of the `Map_Y(D j, X)`. Maps `L ⟶ Map_Y(T, X)` are
  maps `T ⊗ L ⟶ X` over `Y` (`sectionSpaceHomEquiv`), and `- ⊗ L` preserves colimits. The cases
  of pushouts (`isPullback_sectionSpaceRestrictTo_of_isPushout`), coproducts
  (`isLimitSectionSpaceFan`) and sequential colimits (`J = ℕ`, a tower over `ℕᵒᵖ`) follow.
* `hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete` and
  `hasSimplicialHomotopyInverse_piMap`: products preserve maps with simplicial homotopy inverses.
  The homotopies are taken componentwise, so no Kan condition is needed.
* Gluing comparisons. Let `α` be a map of shape diagrams with a compatible map `φ` of their
  colimits. If restriction of sections along each component of `α` has a simplicial homotopy
  inverse, then so does restriction along `φ`. This is proved for diagrams on a discrete category
  (`hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isDiscrete`), with no fibration
  hypothesis on `p`. For a right fibration `p` it is also proved for pushouts along
  monomorphisms (`hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isPushout`, from
  `hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans`) and for sequential colimits of
  monomorphisms (`hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isColimit_nat`, from
  `hasSimplicialHomotopyInverse_limMap_of_kanTowers`).

In terms of the shared right cofinality predicate (HTT Definition 4.1.1.1), the comparisons say
that right cofinal maps glue along colimits over a discrete category, along pushouts of
monomorphisms and along sequential colimits of monomorphisms
(`isRightCofinal_of_isColimit_of_isDiscrete`, `isRightCofinal_of_isPushout` and
`isRightCofinal_of_isColimit_nat`).

This is unit G-U1 of hub tracker #1940, which proves HTT Proposition 4.2.3.14 by a route that is
not the source's. Cofinality of the last-vertex map is checked on standard simplices and glued
along skeleta, using the three gluing statements above. Shared `main` already has the
colimit-to-limit statement and the product statement (see the docstrings of
`isLimitSectionSpaceCone` and `hasSimplicialHomotopyInverse_piMap`). The parts still to upstream
to lean-formalizations (hub #1898) are the cast-free `sectionSpaceRestrictTo` API and the gluing
comparisons, with `hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete`.

The private `hasSimplicialHomotopyInverse_of_arrowIso` and
`hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans` follow the Book's private
`hasSimplicialHomotopyInverse_comp_of_isIso` in
`HigherToposTheory.Chapter2.HomotopyCartesianSquares` and
`hasSimplicialHomotopyInverse_of_kanPullbackSquares` in
`HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy`. Unlike the shared
`hasSimplicialHomotopyInverse_of_iso_square`, the first does not ask for Kan complexes, and the
second uses it to transfer along the pullback isomorphisms.

Two private lemmas in `HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy` nearly
duplicate code here, and this module leaves them unchanged. There,
`hasSimplicialHomotopyInverse_of_discreteLimitComparison` is the special case of
`hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete` for diagrams on `(Discrete J)ᵒᵖ`, and
`hasSimplicialHomotopyInverse_of_coneCompare` transfers a simplicial homotopy inverse of `limMap`
along the isomorphisms of limit points, for cone points that are Kan complexes. The proof of
`hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isColimit_nat` repeats that transfer.
Both overlaps are debt in hub #1898.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe w v u

namespace HigherToposTheory

open SSet

noncomputable section

section RestrictTo

variable {A B C X Y : SSet.{u}}

/-- Restriction of sections along `k` with an explicit identification `k ≫ g = g'` of
the restricted base diagram. For `g' = k ≫ g` it is `sectionSpaceRestriction k p g`. -/
@[expose]
def sectionSpaceRestrictTo (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} (k : A ⟶ B)
    (h : k ≫ g = g') : sectionSpace p g ⟶ sectionSpace p g' :=
  pullback.lift (pullback.fst _ _ ≫ (pre k).app X) (pullback.snd _ _) (by
    subst h
    have h₁ : sectionSpaceRestriction k p g ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ (pre k).app X := pullback.lift_fst _ _ _
    have h₂ : sectionSpaceRestriction k p g ≫ pullback.snd _ _ = pullback.snd _ _ :=
      pullback.lift_snd _ _ _
    rw [← h₁, ← h₂, Category.assoc, Category.assoc, pullback.condition])

/-- Restriction precomposes the function-space coordinate. -/
@[reassoc]
theorem sectionSpaceRestrictTo_fst (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} (k : A ⟶ B)
    (h : k ≫ g = g') :
    sectionSpaceRestrictTo p k h ≫ pullback.fst ((ihom A).map p) (functionSpaceDiagramPoint g') =
      pullback.fst ((ihom B).map p) (functionSpaceDiagramPoint g) ≫ (pre k).app X :=
  pullback.lift_fst _ _ _

/-- Restriction keeps the point coordinate. -/
@[reassoc]
theorem sectionSpaceRestrictTo_snd (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} (k : A ⟶ B)
    (h : k ≫ g = g') :
    sectionSpaceRestrictTo p k h ≫ pullback.snd ((ihom A).map p) (functionSpaceDiagramPoint g') =
      pullback.snd ((ihom B).map p) (functionSpaceDiagramPoint g) :=
  pullback.lift_snd _ _ _

/-- With the definitional identification, `sectionSpaceRestrictTo` is
`sectionSpaceRestriction`. -/
theorem sectionSpaceRestrictTo_rfl (p : X ⟶ Y) (g : B ⟶ Y) (k : A ⟶ B) :
    sectionSpaceRestrictTo p k (rfl : k ≫ g = k ≫ g) = sectionSpaceRestriction k p g :=
  rfl

/-- `sectionSpaceRestrictTo` is `sectionSpaceRestriction` followed by the cast along the
identification of base diagrams. -/
theorem sectionSpaceRestrictTo_eq (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} (k : A ⟶ B)
    (h : k ≫ g = g') :
    sectionSpaceRestrictTo p k h = sectionSpaceRestriction k p g ≫ eqToHom (by rw [h]) := by
  subst h
  rw [eqToHom_refl, Category.comp_id, sectionSpaceRestrictTo_rfl]

/-- On families of sections, restriction precomposes in the shape factor. -/
theorem sectionSpaceHomEquiv_restrictTo (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} (k : A ⟶ B)
    (h : k ≫ g = g') {K : SSet.{u}} (s : K ⟶ sectionSpace p g) :
    (sectionSpaceHomEquiv p g' K (s ≫ sectionSpaceRestrictTo p k h)).val =
      k ▷ K ≫ (sectionSpaceHomEquiv p g K s).val := by
  subst h
  exact sectionSpaceHomEquiv_comp_restriction p g k s

/-- Maps into a section space agree when their families of sections agree. -/
theorem sectionSpace_hom_ext {p : X ⟶ Y} {g : B ⟶ Y} {K : SSet.{u}}
    {s t : K ⟶ sectionSpace p g}
    (w : (sectionSpaceHomEquiv p g K s).val = (sectionSpaceHomEquiv p g K t).val) : s = t :=
  (sectionSpaceHomEquiv p g K).injective (Subtype.ext w)

/-- Restrictions compose. -/
theorem sectionSpaceRestrictTo_comp (p : X ⟶ Y) {g : C ⟶ Y} {g' : B ⟶ Y} {g'' : A ⟶ Y}
    (k : B ⟶ C) (k' : A ⟶ B) (h : k ≫ g = g') (h' : k' ≫ g' = g'') :
    sectionSpaceRestrictTo p k h ≫ sectionSpaceRestrictTo p k' h' =
      sectionSpaceRestrictTo p (k' ≫ k) (by rw [Category.assoc, h, h']) := by
  apply pullback.hom_ext
  · rw [Category.assoc, sectionSpaceRestrictTo_fst, sectionSpaceRestrictTo_fst_assoc,
      sectionSpaceRestrictTo_fst, pre_map, NatTrans.comp_app]
  · rw [Category.assoc, sectionSpaceRestrictTo_snd, sectionSpaceRestrictTo_snd,
      sectionSpaceRestrictTo_snd]

/-- Restriction along the identity is the identity. -/
theorem sectionSpaceRestrictTo_id (p : X ⟶ Y) (g : B ⟶ Y) (h : 𝟙 B ≫ g = g) :
    sectionSpaceRestrictTo p (𝟙 B) h = 𝟙 _ := by
  apply pullback.hom_ext
  · rw [sectionSpaceRestrictTo_fst, pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  · rw [sectionSpaceRestrictTo_snd, Category.id_comp]

/-- Restrictions along equal shape maps are equal. -/
theorem sectionSpaceRestrictTo_congr (p : X ⟶ Y) {g : B ⟶ Y} {g' : A ⟶ Y} {k k' : A ⟶ B}
    (hk : k = k') (h : k ≫ g = g') (h' : k' ≫ g = g') :
    sectionSpaceRestrictTo p k h = sectionSpaceRestrictTo p k' h' := by
  subst hk
  rfl

/-- Two composites of restrictions agree when the composite shape maps agree. -/
theorem sectionSpaceRestrictTo_comm (p : X ⟶ Y) {B' : SSet.{u}} {g : C ⟶ Y} {g₁ : B ⟶ Y}
    {g₃ : B' ⟶ Y} {g₀ : A ⟶ Y} {k₁ : B ⟶ C} {k₂ : A ⟶ B} {k₃ : B' ⟶ C} {k₄ : A ⟶ B'}
    (hk : k₂ ≫ k₁ = k₄ ≫ k₃) (h₁ : k₁ ≫ g = g₁) (h₂ : k₂ ≫ g₁ = g₀) (h₃ : k₃ ≫ g = g₃)
    (h₄ : k₄ ≫ g₃ = g₀) :
    sectionSpaceRestrictTo p k₁ h₁ ≫ sectionSpaceRestrictTo p k₂ h₂ =
      sectionSpaceRestrictTo p k₃ h₃ ≫ sectionSpaceRestrictTo p k₄ h₄ := by
  rw [sectionSpaceRestrictTo_comp, sectionSpaceRestrictTo_comp]
  exact sectionSpaceRestrictTo_congr p hk _ _

/-- The identification of base diagrams does not affect simplicial homotopy inverses. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff (p : X ⟶ Y) {g : B ⟶ Y}
    {g' : A ⟶ Y} (k : A ⟶ B) (h : k ≫ g = g') :
    HasSimplicialHomotopyInverse (sectionSpaceRestrictTo p k h) ↔
      HasSimplicialHomotopyInverse (sectionSpaceRestriction k p g) := by
  subst h
  rfl

end RestrictTo

section Fibration

variable {A B X Y : SSet.{u}}

/-- Restriction of sections of a right fibration along a monomorphism of shapes is a Kan
fibration (between Kan complexes). -/
theorem fibration_sectionSpaceRestriction {p : X ⟶ Y} (hp : rightFibrations p) (k : A ⟶ B)
    [Mono k] (g : B ⟶ Y) : Fibration (sectionSpaceRestriction k p g) := by
  let : KanComplex (sectionSpace p (k ≫ g)) := kanComplex_sectionSpace_right hp _
  apply fibration_of_rightFibrations_of_kanComplex
  obtain ⟨_, -, -, hpb⟩ := isPullback_sectionSpaceRestriction k p g
    (Functor.PullbackObjObj.ofHasPullback internalHom k p)
  exact rightFibrations.of_isPullback hpb (rightFibrations_internalHomComparison hp _)

/-- `fibration_sectionSpaceRestriction` with an explicit identification of the restricted
base diagram. -/
theorem fibration_sectionSpaceRestrictTo {p : X ⟶ Y} (hp : rightFibrations p) (k : A ⟶ B)
    [Mono k] {g : B ⟶ Y} {g' : A ⟶ Y} (h : k ≫ g = g') :
    Fibration (sectionSpaceRestrictTo p k h) := by
  subst h
  exact fibration_sectionSpaceRestriction hp k g

end Fibration

section Colimits

variable {J : Type v} [Category.{w} J] {D : J ⥤ SSet.{u}} {X Y : SSet.{u}}

/-- The section spaces over the legs of a cocone `c` of shapes, composed with a base diagram
`g`, with restriction along the transition maps of the diagram. -/
@[expose, simps]
def sectionSpaceDiagram (c : Cocone D) (p : X ⟶ Y) (g : c.pt ⟶ Y) : Jᵒᵖ ⥤ SSet.{u} where
  obj j := sectionSpace p (c.ι.app j.unop ≫ g)
  map f := sectionSpaceRestrictTo p (D.map f.unop) (c.w_assoc f.unop g)
  map_id j := by
    apply pullback.hom_ext
    · rw [sectionSpaceRestrictTo_fst, unop_id, D.map_id, pre_id, NatTrans.id_app,
        Category.comp_id, Category.id_comp]
    · rw [sectionSpaceRestrictTo_snd, Category.id_comp]
  map_comp f f' := by
    rw [sectionSpaceRestrictTo_comp]
    apply pullback.hom_ext
    · rw [sectionSpaceRestrictTo_fst, sectionSpaceRestrictTo_fst, unop_comp, D.map_comp]
    · rw [sectionSpaceRestrictTo_snd, sectionSpaceRestrictTo_snd]

/-- Sections over the vertex of a cocone restrict to sections over its legs. -/
@[expose, simps]
def sectionSpaceCone (c : Cocone D) (p : X ⟶ Y) (g : c.pt ⟶ Y) :
    Cone (sectionSpaceDiagram c p g) where
  pt := sectionSpace p g
  π :=
    { app j := sectionSpaceRestriction (B := c.pt) (c.ι.app j.unop) p g
      naturality j j' f := by
        change 𝟙 _ ≫ sectionSpaceRestrictTo (B := c.pt) p (c.ι.app j'.unop) rfl =
          sectionSpaceRestrictTo (B := c.pt) p (c.ι.app j.unop) rfl ≫
            sectionSpaceRestrictTo p (D.map f.unop) (c.w_assoc f.unop g)
        rw [Category.id_comp, sectionSpaceRestrictTo_comp]
        apply pullback.hom_ext
        · rw [sectionSpaceRestrictTo_fst, sectionSpaceRestrictTo_fst, c.w]
        · rw [sectionSpaceRestrictTo_snd, sectionSpaceRestrictTo_snd] }

/-- Over a right fibration the section spaces over the legs of a cocone are Kan complexes. -/
theorem kanComplex_sectionSpaceDiagram_obj (c : Cocone D) {p : X ⟶ Y} (hp : rightFibrations p)
    (g : c.pt ⟶ Y) (j : Jᵒᵖ) : ((sectionSpaceDiagram c p g).obj j).KanComplex :=
  kanComplex_sectionSpace_right hp _

/-- Over a right fibration, restriction along a monomorphism of the shape diagram is a Kan
fibration of section spaces. -/
theorem fibration_sectionSpaceDiagram_map (c : Cocone D) {p : X ⟶ Y} (hp : rightFibrations p)
    (g : c.pt ⟶ Y) {j j' : J} (u : j ⟶ j') [Mono (D.map u)] :
    Fibration ((sectionSpaceDiagram c p g).map u.op) :=
  fibration_sectionSpaceRestrictTo hp (D.map u) (c.w_assoc u g)

/-- Gluing a compatible family of maps out of the products of the shapes with `L`. -/
private def glue {c : Cocone D} (hc : IsColimit c) {L : SSet.{u}} (f : ∀ j, D.obj j ⊗ L ⟶ X)
    (hf : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), D.map u ▷ L ≫ f j' = f j) : c.pt ⊗ L ⟶ X :=
  (isColimitOfPreserves (tensorRight L) hc).desc
    { pt := X
      ι := { app j := f j
             naturality _ _ u := (hf u).trans (Category.comp_id _).symm } }

private theorem glue_fac {c : Cocone D} (hc : IsColimit c) {L : SSet.{u}}
    (f : ∀ j, D.obj j ⊗ L ⟶ X) (hf : ∀ ⦃j j' : J⦄ (u : j ⟶ j'), D.map u ▷ L ≫ f j' = f j)
    (j : J) : c.ι.app j ▷ L ≫ glue hc f hf = f j :=
  (isColimitOfPreserves (tensorRight L) hc).fac _ j

private theorem glue_hom_ext {c : Cocone D} (hc : IsColimit c) {L Z : SSet.{u}}
    {F F' : c.pt ⊗ L ⟶ Z} (h : ∀ j, c.ι.app j ▷ L ≫ F = c.ι.app j ▷ L ≫ F') : F = F' :=
  (isColimitOfPreserves (tensorRight L) hc).hom_ext h

/-- The section spaces of a colimit of shapes form the limit of the section spaces over the
legs: `Map_Y(colim D, X) ≅ lim Map_Y(D j, X)`.

Shared `main` now has `LeanFormalizations.Quasicategories.sectionSpaceFunctor` and
`LeanFormalizations.Quasicategories.isLimit_sectionSpaceFunctor` (lean-formalizations PR #715),
which state this for a colimit in `Over Y`, with `eqToHom` casts in the transition maps. This
cast-free form, built from `sectionSpaceRestrictTo`, should be reconciled with them at the next
pin bump (hub #1898). -/
def isLimitSectionSpaceCone {c : Cocone D} (hc : IsColimit c) (p : X ⟶ Y) (g : c.pt ⟶ Y) :
    IsLimit (sectionSpaceCone c p g) := by
  let fam (s : Cone (sectionSpaceDiagram c p g)) (j : J) : D.obj j ⊗ s.pt ⟶ X :=
    (sectionSpaceHomEquiv p (c.ι.app j ≫ g) s.pt (s.π.app (Opposite.op j))).val
  have hfam (s : Cone (sectionSpaceDiagram c p g)) ⦃j j' : J⦄ (u : j ⟶ j') :
      D.map u ▷ s.pt ≫ fam s j' = fam s j := by
    have h := sectionSpaceHomEquiv_restrictTo (K := s.pt) p (D.map u) (c.w_assoc u g)
      (s.π.app (Opposite.op j'))
    have hw : s.π.app (Opposite.op j') ≫ sectionSpaceRestrictTo p (D.map u) (c.w_assoc u g) =
        s.π.app (Opposite.op j) := s.w u.op
    exact ((congrArg (fun t ↦ (sectionSpaceHomEquiv p (c.ι.app j ≫ g) s.pt t).val)
      hw).symm.trans h).symm
  have hglue (s : Cone (sectionSpaceDiagram c p g)) :
      glue hc (fam s) (hfam s) ≫ p = CartesianMonoidalCategory.fst c.pt s.pt ≫ g := by
    apply glue_hom_ext hc
    intro j
    rw [← Category.assoc, glue_fac]
    exact (sectionSpaceHomEquiv p (c.ι.app j ≫ g) s.pt (s.π.app (Opposite.op j))).property.trans
      (CartesianMonoidalCategory.whiskerRight_fst_assoc _ _ _).symm
  have hval {L : SSet.{u}} (m : L ⟶ sectionSpace p g) (j : Jᵒᵖ) :
      (sectionSpaceHomEquiv p (c.ι.app j.unop ≫ g) L
        (m ≫ (sectionSpaceCone c p g).π.app j)).val =
        c.ι.app j.unop ▷ L ≫ (sectionSpaceHomEquiv p g L m).val :=
    sectionSpaceHomEquiv_comp_restriction p g (c.ι.app j.unop) m
  exact
    { lift s := (sectionSpaceHomEquiv p g s.pt).symm ⟨glue hc (fam s) (hfam s), hglue s⟩
      fac s j := by
        apply sectionSpace_hom_ext
        refine (hval _ j).trans ?_
        rw [Equiv.apply_symm_apply]
        exact glue_fac hc (fam s) (hfam s) j.unop
      uniq s m hm := by
        apply sectionSpace_hom_ext
        rw [Equiv.apply_symm_apply]
        apply glue_hom_ext hc
        intro j
        exact (hval m (Opposite.op j)).symm.trans
          ((congrArg (fun t ↦ (sectionSpaceHomEquiv p (c.ι.app j ≫ g) s.pt t).val)
            (hm (Opposite.op j))).trans (glue_fac hc (fam s) (hfam s) j).symm) }

end Colimits

section Pushouts

variable {A B T T' X Y : SSet.{u}}

/-- Sections over a pushout of shapes form the pullback of the sections over the pieces, under
the actual restriction maps: `Map_Y(T ⊔_A B, X) ≅ Map_Y(T, X) ×_{Map_Y(A, X)} Map_Y(B, X)`. -/
theorem isPullback_sectionSpaceRestrictTo_of_isPushout {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'}
    {b : B ⟶ T'} (h : IsPushout a i j b) (p : X ⟶ Y) {g : T' ⟶ Y} {gT : T ⟶ Y} {gB : B ⟶ Y}
    {gA : A ⟶ Y} (hj : j ≫ g = gT) (hb : b ≫ g = gB) (ha : a ≫ gT = gA) (hi : i ≫ gB = gA) :
    IsPullback (sectionSpaceRestrictTo p j hj) (sectionSpaceRestrictTo p b hb)
      (sectionSpaceRestrictTo p a ha) (sectionSpaceRestrictTo p i hi) := by
  have w : sectionSpaceRestrictTo p j hj ≫ sectionSpaceRestrictTo p a ha =
      sectionSpaceRestrictTo p b hb ≫ sectionSpaceRestrictTo p i hi := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, sectionSpaceRestrictTo_fst, sectionSpaceRestrictTo_fst,
        sectionSpaceRestrictTo_fst_assoc, sectionSpaceRestrictTo_fst_assoc, ← NatTrans.comp_app,
        ← NatTrans.comp_app, ← pre_map, ← pre_map, h.w]
    · rw [Category.assoc, Category.assoc, sectionSpaceRestrictTo_snd, sectionSpaceRestrictTo_snd,
        sectionSpaceRestrictTo_snd, sectionSpaceRestrictTo_snd]
  let H (L : SSet.{u}) : IsPushout (a ▷ L) (i ▷ L) (j ▷ L) (b ▷ L) :=
    (tensorRight L).map_isPushout h
  let Cone' := PullbackCone (sectionSpaceRestrictTo p a ha) (sectionSpaceRestrictTo p i hi)
  have compat (s : Cone') :
      a ▷ s.pt ≫ (sectionSpaceHomEquiv p gT s.pt s.fst).val =
        i ▷ s.pt ≫ (sectionSpaceHomEquiv p gB s.pt s.snd).val := by
    rw [← sectionSpaceHomEquiv_restrictTo p a ha, ← sectionSpaceHomEquiv_restrictTo p i hi,
      s.condition]
  let F (s : Cone') : T' ⊗ s.pt ⟶ X :=
    (H s.pt).desc (sectionSpaceHomEquiv p gT s.pt s.fst).val
      (sectionSpaceHomEquiv p gB s.pt s.snd).val (compat s)
  have hF (s : Cone') : F s ≫ p = CartesianMonoidalCategory.fst T' s.pt ≫ g := by
    apply (H s.pt).hom_ext
    · rw [(H s.pt).inl_desc_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc, hj]
      exact (sectionSpaceHomEquiv p gT s.pt s.fst).property
    · rw [(H s.pt).inr_desc_assoc, CartesianMonoidalCategory.whiskerRight_fst_assoc, hb]
      exact (sectionSpaceHomEquiv p gB s.pt s.snd).property
  let lift (s : Cone') : s.pt ⟶ sectionSpace p g :=
    (sectionSpaceHomEquiv p g s.pt).symm ⟨F s, hF s⟩
  have hval (s : Cone') : (sectionSpaceHomEquiv p g s.pt (lift s)).val = F s := by
    simp only [lift, Equiv.apply_symm_apply]
  refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w lift (fun s ↦ ?_) (fun s ↦ ?_)
    (fun s m hm₁ hm₂ ↦ ?_))
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_restrictTo, hval]
    exact (H s.pt).inl_desc _ _ _
  · apply sectionSpace_hom_ext
    rw [sectionSpaceHomEquiv_restrictTo, hval]
    exact (H s.pt).inr_desc _ _ _
  · apply sectionSpace_hom_ext
    rw [hval]
    apply (H s.pt).hom_ext
    · rw [← sectionSpaceHomEquiv_restrictTo p j hj, hm₁]
      exact ((H s.pt).inl_desc _ _ _).symm
    · rw [← sectionSpaceHomEquiv_restrictTo p b hb, hm₂]
      exact ((H s.pt).inr_desc _ _ _).symm

/-- `isPullback_sectionSpaceRestrictTo_of_isPushout` with the restrictions of the given base
diagram `g`. -/
theorem isPullback_sectionSpaceRestriction_of_isPushout {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'}
    {b : B ⟶ T'} (h : IsPushout a i j b) (p : X ⟶ Y) (g : T' ⟶ Y) :
    IsPullback (sectionSpaceRestriction j p g) (sectionSpaceRestriction b p g)
      (sectionSpaceRestriction a p (j ≫ g))
      (sectionSpaceRestriction i p (b ≫ g) ≫ eqToHom (by rw [h.w_assoc])) := by
  rw [← sectionSpaceRestrictTo_eq p i (h.w_assoc g).symm]
  exact isPullback_sectionSpaceRestrictTo_of_isPushout h p rfl rfl rfl (h.w_assoc g).symm

end Pushouts

section Products

/-- Simplicial homotopy inverses transfer along isomorphisms of arrows. Unlike
`hasSimplicialHomotopyInverse_of_iso_square`, no object needs to be a Kan complex. -/
private theorem hasSimplicialHomotopyInverse_of_arrowIso {A B A' B' : SSet.{u}} {f : A ⟶ B}
    {f' : A' ⟶ B'} (a : A ≅ A') (b : B ≅ B') (w : f ≫ b.hom = a.hom ≫ f')
    (hf : HasSimplicialHomotopyInverse f) : HasSimplicialHomotopyInverse f' := by
  obtain ⟨t, ⟨H₁⟩, ⟨H₂⟩⟩ := hf
  have hf' : f' = a.inv ≫ f ≫ b.hom := by rw [w, Iso.inv_hom_id_assoc]
  refine ⟨b.inv ≫ t ≫ a.hom, ?_, ?_⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₁ a.hom
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp a.inv K
    have e₁ : f' ≫ b.inv ≫ t ≫ a.hom = a.inv ≫ (f ≫ t) ≫ a.hom := by
      simp only [hf', Category.assoc, Iso.hom_inv_id_assoc]
    have e₂ : 𝟙 A' = a.inv ≫ 𝟙 A ≫ a.hom := by simp
    rw [e₁, e₂]
    exact ⟨L⟩
  · obtain ⟨K⟩ := KanHomotopyCategory.homotopy_postcomp H₂ b.hom
    obtain ⟨L⟩ := KanHomotopyCategory.homotopy_precomp b.inv K
    have e₁ : (b.inv ≫ t ≫ a.hom) ≫ f' = b.inv ≫ (t ≫ f) ≫ b.hom := by
      simp only [hf', Category.assoc, Iso.hom_inv_id_assoc]
    have e₂ : 𝟙 B' = b.inv ≫ 𝟙 B ≫ b.hom := by simp
    rw [e₁, e₂]
    exact ⟨L⟩

/-- A family of maps out of a fixed object into a functor on a discrete category is a cone. -/
private def discreteCone {K : Type v} [Category.{w} K] [IsDiscrete K] {F : K ⥤ SSet.{u}}
    (P : SSet.{u}) (f : ∀ k, P ⟶ F.obj k) : Cone F where
  pt := P
  π :=
    { app := f
      naturality k k' u := by
        obtain rfl := IsDiscrete.eq_of_hom u
        rw [Subsingleton.elim u (𝟙 k), F.map_id]
        exact (Category.id_comp _).trans (Category.comp_id _).symm }

/-- A map between limits of diagrams over a discrete category, induced by a levelwise family of
maps with simplicial homotopy inverses, has a simplicial homotopy inverse. This is the case of
products. -/
theorem hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete {K : Type v} [Category.{w} K]
    [IsDiscrete K] {F G : K ⥤ SSet.{u}} (α : F ⟶ G) {cF : Cone F} (hF : IsLimit cF)
    {cG : Cone G} (hG : IsLimit cG) (φ : cF.pt ⟶ cG.pt)
    (hφ : ∀ k, φ ≫ cG.π.app k = cF.π.app k ≫ α.app k)
    (hα : ∀ k, HasSimplicialHomotopyInverse (α.app k)) : HasSimplicialHomotopyInverse φ := by
  have asFan {D : K ⥤ SSet.{u}} {c : Cone D} (hc : IsLimit c) :
      IsLimit (Fan.mk c.pt c.π.app) :=
    Fan.IsLimit.mk _ (fun s ↦ hc.lift (discreteCone s.pt s.proj))
      (fun s k ↦ hc.fac (discreteCone s.pt s.proj) k)
      (fun s m hm ↦ hc.hom_ext fun k ↦
        (hm k).trans (hc.fac (discreteCone s.pt s.proj) k).symm)
  exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_limit_fans
    (asFan hF) (asFan hG) φ α.app hφ hα

/-- A product of maps with simplicial homotopy inverses has a simplicial homotopy inverse.

Shared `main` now has `LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_piMap`
with the same signature (lean-formalizations PR #712). This Book copy is to be deleted at the
next pin bump (hub #1898). -/
theorem hasSimplicialHomotopyInverse_piMap {I : Type u} {A B : I → SSet.{u}}
    (f : ∀ i, A i ⟶ B i) (hf : ∀ i, HasSimplicialHomotopyInverse (f i)) :
    HasSimplicialHomotopyInverse (Limits.Pi.map f) :=
  hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete
    (Discrete.natTrans fun i ↦ f i.as : Discrete.functor A ⟶ Discrete.functor B)
    (limit.isLimit _) (limit.isLimit _) (Limits.Pi.map f)
    (fun i ↦ by
      simp only [limit.cone_π, Discrete.natTrans_app]
      exact Pi.map_π f i.as) (fun i ↦ hf i.as)

end Products

section Coproducts

variable {X Y : SSet.{u}}

/-- Sections over a coproduct of shapes form the product of the sections over the summands:
`Map_Y(∐ Tᵢ, X) ≅ ∏ Map_Y(Tᵢ, X)`. -/
def isLimitSectionSpaceFan {I : Type v} {T : I → SSet.{u}} {c : Cofan T} (hc : IsColimit c)
    (p : X ⟶ Y) (g : c.pt ⟶ Y) :
    IsLimit (Fan.mk (sectionSpace p g) fun i ↦ sectionSpaceRestriction (c.inj i) p g) :=
  let hl := isLimitSectionSpaceCone hc p g
  let cone (s : Fan fun i ↦ sectionSpace p (c.inj i ≫ g)) :
      Cone (sectionSpaceDiagram c p g) :=
    discreteCone s.pt fun j ↦ s.proj j.unop.as
  Fan.IsLimit.mk _ (fun s ↦ hl.lift (cone s)) (fun s i ↦ hl.fac (cone s) (Opposite.op ⟨i⟩))
    (fun s m hm ↦ hl.uniq (cone s) m fun j ↦ hm j.unop.as)

end Coproducts

section Comparison

variable {J : Type v} [Category.{w} J] {D D' : J ⥤ SSet.{u}} {X Y : SSet.{u}}

/-- The identification of base diagrams used by `sectionSpaceDiagramMap`. -/
theorem sectionSpaceDiagramMap_w {c : Cocone D} {c' : Cocone D'} {α : D' ⟶ D} {φ : c'.pt ⟶ c.pt}
    (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j) (g : c.pt ⟶ Y) (j : J) :
    α.app j ≫ c.ι.app j ≫ g = c'.ι.app j ≫ φ ≫ g := by
  rw [← Category.assoc, ← hφ, Category.assoc]

/-- Restriction along a map of shape diagrams, compatible with a map `φ` of cocone vertices, as a
map of the diagrams of section spaces. -/
@[expose, simps]
def sectionSpaceDiagramMap (c : Cocone D) (c' : Cocone D') (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt)
    (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j) (p : X ⟶ Y) (g : c.pt ⟶ Y) :
    sectionSpaceDiagram c p g ⟶ sectionSpaceDiagram c' p (φ ≫ g) where
  app j := sectionSpaceRestrictTo p (α.app j.unop) (sectionSpaceDiagramMap_w hφ g j.unop)
  naturality j j' f :=
    (sectionSpaceRestrictTo_comp p (D.map f.unop) (α.app j'.unop) (c.w_assoc f.unop g)
      (sectionSpaceDiagramMap_w hφ g j'.unop)).trans
      ((sectionSpaceRestrictTo_congr p (α.naturality f.unop).symm _ _).trans
        (sectionSpaceRestrictTo_comp p (α.app j.unop) (D'.map f.unop)
          (sectionSpaceDiagramMap_w hφ g j.unop) (c'.w_assoc f.unop (φ ≫ g))).symm)

/-- The restriction along `φ` is the map of limits induced by `sectionSpaceDiagramMap`. -/
theorem sectionSpaceRestriction_comp_sectionSpaceCone_π (c : Cocone D) (c' : Cocone D')
    (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt) (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j)
    (p : X ⟶ Y) (g : c.pt ⟶ Y) (j : Jᵒᵖ) :
    sectionSpaceRestriction φ p g ≫ (sectionSpaceCone c' p (φ ≫ g)).π.app j =
      (sectionSpaceCone c p g).π.app j ≫ (sectionSpaceDiagramMap c c' α φ hφ p g).app j :=
  (sectionSpaceRestrictTo_comp (C := c.pt) p φ (c'.ι.app j.unop) rfl rfl).trans
    ((sectionSpaceRestrictTo_congr p (hφ j.unop) _ _).trans
      (sectionSpaceRestrictTo_comp (C := c.pt) p (c.ι.app j.unop) (α.app j.unop) rfl
        (sectionSpaceDiagramMap_w hφ g j.unop)).symm)

/-- Restriction of sections along a map of colimits of shapes indexed by a discrete category
(coproducts) has a simplicial homotopy inverse if it has one on each summand. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isDiscrete [IsDiscrete J]
    {c : Cocone D} (hc : IsColimit c) {c' : Cocone D'} (hc' : IsColimit c') (α : D' ⟶ D)
    (φ : c'.pt ⟶ c.pt) (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j) (p : X ⟶ Y)
    (g : c.pt ⟶ Y)
    (h : ∀ j, HasSimplicialHomotopyInverse (sectionSpaceRestriction (α.app j) p (c.ι.app j ≫ g))) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction φ p g) :=
  hasSimplicialHomotopyInverse_of_isLimit_of_isDiscrete (sectionSpaceDiagramMap c c' α φ hφ p g)
    (isLimitSectionSpaceCone hc p g) (isLimitSectionSpaceCone hc' p (φ ≫ g)) _
    (sectionSpaceRestriction_comp_sectionSpaceCone_π c c' α φ hφ p g)
    fun j ↦ (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p (α.app j.unop)
      (sectionSpaceDiagramMap_w hφ g j.unop)).2 (h j.unop)

end Comparison

section Towers

variable {D D' : ℕ ⥤ SSet.{u}} {X Y : SSet.{u}}

/-- Restriction of sections of a right fibration along a map of sequential colimits of
monomorphisms has a simplicial homotopy inverse if it has one at each stage. The section spaces
over a sequential colimit form the limit of a tower of Kan fibrations between Kan complexes. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isColimit_nat
    {c : Cocone D} (hc : IsColimit c) {c' : Cocone D'} (hc' : IsColimit c')
    (hD : ∀ n, Mono (D.map (homOfLE (Nat.le_add_right n 1))))
    (hD' : ∀ n, Mono (D'.map (homOfLE (Nat.le_add_right n 1))))
    (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt) (hφ : ∀ n, c'.ι.app n ≫ φ = α.app n ≫ c.ι.app n)
    {p : X ⟶ Y} (hp : rightFibrations p) (g : c.pt ⟶ Y)
    (h : ∀ n, HasSimplicialHomotopyInverse (sectionSpaceRestriction (α.app n) p (c.ι.app n ≫ g))) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction φ p g) := by
  let F := sectionSpaceDiagram c p g
  let G := sectionSpaceDiagram c' p (φ ≫ g)
  let β := sectionSpaceDiagramMap c c' α φ hφ p g
  have hβ : HasSimplicialHomotopyInverse (limMap β) :=
    hasSimplicialHomotopyInverse_limMap_of_kanTowers β
      (fun n ↦ kanComplex_sectionSpaceDiagram_obj c hp g (Opposite.op n))
      (fun n ↦ kanComplex_sectionSpaceDiagram_obj c' hp (φ ≫ g) (Opposite.op n))
      (fun n ↦ have := hD n; fibration_sectionSpaceDiagram_map c hp g _)
      (fun n ↦ have := hD' n; fibration_sectionSpaceDiagram_map c' hp (φ ≫ g) _)
      (fun n ↦ (hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p (α.app n)
        (sectionSpaceDiagramMap_w hφ g n)).2 (h n))
  let hF := isLimitSectionSpaceCone hc p g
  let hG := isLimitSectionSpaceCone hc' p (φ ≫ g)
  refine hasSimplicialHomotopyInverse_of_arrowIso
    (hF.conePointUniqueUpToIso (limit.isLimit F)).symm
    (hG.conePointUniqueUpToIso (limit.isLimit G)).symm ?_ hβ
  refine hG.hom_ext fun j ↦ ?_
  have h₁ := IsLimit.conePointUniqueUpToIso_inv_comp hG (limit.isLimit G) j
  have h₂ := IsLimit.conePointUniqueUpToIso_inv_comp hF (limit.isLimit F) j
  have h₃ := sectionSpaceRestriction_comp_sectionSpaceCone_π c c' α φ hφ p g j
  exact (Category.assoc _ _ _).trans <| (congrArg (limMap β ≫ ·) h₁).trans <|
    (limMap_π β j).trans <| (congrArg (· ≫ β.app j) h₂.symm).trans <|
    (Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) h₃.symm).trans (Category.assoc _ _ _).symm

end Towers

section PushoutComparison

/-- A comparison of two pullback squares over Kan cospans, whose legs `p` and `p'` are Kan
fibrations, by simplicial homotopy equivalences on the cospans is one on the vertices. -/
private theorem hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans
    {A B S P A' B' S' P' : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [S.KanComplex] [A'.KanComplex] [B'.KanComplex] [S'.KanComplex]
    {p : B ⟶ S} [Fibration p] {t : A ⟶ S} {p' : B' ⟶ S'} [Fibration p'] {t' : A' ⟶ S'}
    {l : P ⟶ B} {r : P ⟶ A} (h : IsPullback l r p t)
    {l' : P' ⟶ B'} {r' : P' ⟶ A'} (h' : IsPullback l' r' p' t')
    (a : A ⟶ A') (b : B ⟶ B') (z : S ⟶ S') (f : P ⟶ P')
    (ha : a ≫ t' = t ≫ z) (hb : b ≫ p' = p ≫ z) (hl : f ≫ l' = l ≫ b) (hr : f ≫ r' = r ≫ a)
    (hA : HasSimplicialHomotopyInverse a) (hB : HasSimplicialHomotopyInverse b)
    (hS : HasSimplicialHomotopyInverse z) : HasSimplicialHomotopyInverse f := by
  refine hasSimplicialHomotopyInverse_of_arrowIso h.isoPullback.symm h'.isoPullback.symm ?_
    (hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans a b z ha hb hA hB hS)
  apply h'.hom_ext
  · simp only [Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_fst, hl,
      IsPullback.isoPullback_inv_fst_assoc, pullback.map, pullback.lift_fst]
  · simp only [Iso.symm_hom, Category.assoc, IsPullback.isoPullback_inv_snd, hr,
      IsPullback.isoPullback_inv_snd_assoc, pullback.map, pullback.lift_snd]

variable {A B T T' A' B' S S' X Y : SSet.{u}}

/-- Restriction of sections of a right fibration along a map of pushouts of monomorphisms has a
simplicial homotopy inverse if it has one on the two pieces and on their intersection.

The monomorphism is the second leg `i` of `IsPushout a i j b` (and `i'` of the other square). This
matches Mathlib's `SSet.relativeCellComplexOfMono.isPushout` without flipping. Some shared and
Book lemmas take the monomorphism as the first leg instead. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isPushout
    {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'} (h : IsPushout a i j b) [Mono i]
    {a' : A' ⟶ S} {i' : A' ⟶ B'} {j' : S ⟶ S'} {b' : B' ⟶ S'} (h' : IsPushout a' i' j' b')
    [Mono i'] (αA : A' ⟶ A) (αB : B' ⟶ B) (αT : S ⟶ T) (φ : S' ⟶ T')
    (ha : a' ≫ αT = αA ≫ a) (hi : i' ≫ αB = αA ≫ i) (hj : j' ≫ φ = αT ≫ j)
    (hb : b' ≫ φ = αB ≫ b) {p : X ⟶ Y} (hp : rightFibrations p) (g : T' ⟶ Y)
    (hA : HasSimplicialHomotopyInverse (sectionSpaceRestriction αA p (a ≫ j ≫ g)))
    (hB : HasSimplicialHomotopyInverse (sectionSpaceRestriction αB p (b ≫ g)))
    (hT : HasSimplicialHomotopyInverse (sectionSpaceRestriction αT p (j ≫ g))) :
    HasSimplicialHomotopyInverse (sectionSpaceRestriction φ p g) := by
  have wT : αT ≫ j ≫ g = j' ≫ φ ≫ g := by rw [← Category.assoc, ← hj, Category.assoc]
  have wB : αB ≫ b ≫ g = b' ≫ φ ≫ g := by rw [← Category.assoc, ← hb, Category.assoc]
  have wA : αA ≫ a ≫ j ≫ g = a' ≫ j' ≫ φ ≫ g := by
    rw [← Category.assoc, ← ha, Category.assoc, wT]
  let : (sectionSpace p (j ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (b ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (a ≫ j ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (j' ≫ φ ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (b' ≫ φ ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : (sectionSpace p (a' ≫ j' ≫ φ ≫ g)).KanComplex := kanComplex_sectionSpace_right hp _
  let : Fibration (sectionSpaceRestrictTo p i (h.w_assoc g).symm) :=
    fibration_sectionSpaceRestrictTo hp i _
  let : Fibration (sectionSpaceRestrictTo p i' (h'.w_assoc (φ ≫ g)).symm) :=
    fibration_sectionSpaceRestrictTo hp i' _
  exact hasSimplicialHomotopyInverse_of_isPullback_of_kanCospans
    (isPullback_sectionSpaceRestrictTo_of_isPushout h p rfl rfl rfl (h.w_assoc g).symm).flip
    (isPullback_sectionSpaceRestrictTo_of_isPushout h' p rfl rfl rfl
      (h'.w_assoc (φ ≫ g)).symm).flip
    (sectionSpaceRestrictTo p αT wT) (sectionSpaceRestrictTo p αB wB)
    (sectionSpaceRestrictTo p αA wA) (sectionSpaceRestriction φ p g)
    (sectionSpaceRestrictTo_comm p ha wT rfl rfl wA)
    (sectionSpaceRestrictTo_comm p hi wB (h'.w_assoc (φ ≫ g)).symm (h.w_assoc g).symm wA)
    (sectionSpaceRestrictTo_comm p hb rfl rfl rfl wB)
    (sectionSpaceRestrictTo_comm p hj rfl rfl rfl wT)
    ((hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p αT wT).2 hT)
    ((hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p αB wB).2 hB)
    ((hasSimplicialHomotopyInverse_sectionSpaceRestrictTo_iff p αA wA).2 hA)

end PushoutComparison

section Cofinality

variable {J : Type v} [Category.{w} J] {D D' : J ⥤ SSet.{u}}

/-- Right cofinal maps glue along colimits over a discrete category. For example, a coproduct
of right cofinal maps is right cofinal. -/
theorem isRightCofinal_of_isColimit_of_isDiscrete [IsDiscrete J] {c : Cocone D}
    (hc : IsColimit c) {c' : Cocone D'} (hc' : IsColimit c') (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt)
    (hφ : ∀ j, c'.ι.app j ≫ φ = α.app j ≫ c.ι.app j) (h : ∀ j, IsRightCofinal (α.app j)) :
    IsRightCofinal φ := fun _ p hp ↦
  hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isDiscrete hc hc' α φ hφ p (𝟙 _)
    fun j ↦ (h j).hasSimplicialHomotopyInverse_restriction hp _

/-- Right cofinal maps glue along sequential colimits of monomorphisms. -/
theorem isRightCofinal_of_isColimit_nat {D D' : ℕ ⥤ SSet.{u}} {c : Cocone D} (hc : IsColimit c)
    {c' : Cocone D'} (hc' : IsColimit c')
    (hD : ∀ n, Mono (D.map (homOfLE (Nat.le_add_right n 1))))
    (hD' : ∀ n, Mono (D'.map (homOfLE (Nat.le_add_right n 1))))
    (α : D' ⟶ D) (φ : c'.pt ⟶ c.pt) (hφ : ∀ n, c'.ι.app n ≫ φ = α.app n ≫ c.ι.app n)
    (h : ∀ n, IsRightCofinal (α.app n)) : IsRightCofinal φ := fun _ _ hp ↦
  hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isColimit_nat hc hc' hD hD' α φ hφ hp
    (𝟙 _) fun n ↦ (h n).hasSimplicialHomotopyInverse_restriction hp _

/-- Right cofinal maps glue along pushouts of monomorphisms.

The monomorphism is the second leg `i` of `IsPushout a i j b` (and `i'` of the other square). This
matches Mathlib's `SSet.relativeCellComplexOfMono.isPushout` without flipping. Some shared and
Book lemmas take the monomorphism as the first leg instead. -/
theorem isRightCofinal_of_isPushout {A B T T' A' B' S S' : SSet.{u}}
    {a : A ⟶ T} {i : A ⟶ B} {j : T ⟶ T'} {b : B ⟶ T'} (h : IsPushout a i j b) [Mono i]
    {a' : A' ⟶ S} {i' : A' ⟶ B'} {j' : S ⟶ S'} {b' : B' ⟶ S'} (h' : IsPushout a' i' j' b')
    [Mono i'] {αA : A' ⟶ A} {αB : B' ⟶ B} {αT : S ⟶ T} (φ : S' ⟶ T')
    (ha : a' ≫ αT = αA ≫ a) (hi : i' ≫ αB = αA ≫ i) (hj : j' ≫ φ = αT ≫ j)
    (hb : b' ≫ φ = αB ≫ b) (hA : IsRightCofinal αA) (hB : IsRightCofinal αB)
    (hT : IsRightCofinal αT) : IsRightCofinal φ := fun _ _ hp ↦
  hasSimplicialHomotopyInverse_sectionSpaceRestriction_of_isPushout h h' αA αB αT φ ha hi hj hb
    hp (𝟙 _) (hA.hasSimplicialHomotopyInverse_restriction hp _)
    (hB.hasSimplicialHomotopyInverse_restriction hp _)
    (hT.hasSimplicialHomotopyInverse_restriction hp _)

end Cofinality

end

end HigherToposTheory
