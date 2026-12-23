module

public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.LeftAdjointableReflections

import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter4.SpacesLimitExistence
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.SheafLimits
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import Mathlib.Topology.NoetherianSpace
import Mathlib.Topology.Order

/-!
# Global sections on a coherent space and base change

Let `X` be a coherent topological space.
[HTT Corollary 7.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=798) states that the
global sections functor `Γ : Shv(X) ⟶ 𝒮` is a proper map of ∞-topoi. Its proof is that of
Corollary 7.3.4.11, with Theorem 7.3.5.2 in place of Corollary 7.3.4.10. By Theorem 7.3.3.9 the
fibre product `Shv(X) ×_𝒮 𝒴` in `RTop` is `Shv(X; 𝒴)`, so the corollary says: for every geometric
morphism `f_* : 𝒴'' ⟶ 𝒴'` the square
```
  Shv(X; 𝒴'') --f_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----f_*----->  𝒴'
```
is left adjointable (HTT Definition 7.3.1.2). We prove this square statement.

## Proof

By Theorem 7.3.5.2 the restriction `Shv(X; C) ⟶ Shv₀(X; C)` to the functors on compact open subsets
that satisfy conditions (1) and (2) of that theorem is an equivalence. These conditions concern a
final object and pullback squares. So they are preserved by `f_*` and by the left exact inverse
image `f^*`. On `Fun(N(U₀(X))ᵒᵖ, C)` composition with `f^*` is left adjoint to composition with
`f_*`, and the unit is composition with the unit of `f^* ⊣ f_*`
(`AdjunctionUnitTransformation.exists_adjunction_postcompose`). This adjunction restricts to `Shv₀`.
As `X` is compact, `Γ` is evaluation at the compact open set `X`. So `Γ` carries the unit at `F` to
the unit at `F(X)`, and the push-pull transformation is an isomorphism by the triangle identity.
Finally, a square whose vertical functors are equivalences is left adjointable, and left
adjointable squares can be pasted.

## Comparison with the printed statement

Definition 7.3.1.4 of proper geometric morphisms quantifies over Cartesian rectangles in `RTop`.
The ∞-category `RTop` (Definition 6.3.1.5), its fibre products (Proposition 6.3.4.6) and their
identification with `Shv(X; 𝒴)` (Theorem 7.3.3.9) are not in the Book. Neither is the existence of
small limits in an ∞-topos (Corollary 5.5.2.4). The geometric morphism form
`GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections` therefore assumes the limits used
in Theorem 7.3.5.2 in `𝒴'` and `𝒴''`. For sheaves of spaces these limits are constructed in
`isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor`.

## Main results

- `isLeftAdjointable_of_isEquivalence_vertical`: a square of categories whose vertical functors are
  equivalences, and whose horizontal functors have left adjoints, is left adjointable.
- `isLeftAdjointableSquare_paste_strict`: pasting of strictly commutative left adjointable squares.
- `compactOpenSheavesPostcompose` and `sheavesPostcompose`: composition with a functor that
  preserves the relevant limits, on `Shv₀(X; C)` and on `Shv(X; C)`.
- `isLeftAdjointableSquare_compactOpenGlobalSections`: the square for `Shv₀`.
- `isLeftAdjointableSquare_sheafGlobalSections`: the square for `Shv`, for an adjunction `f ⊣ g`
  of quasicategories with left exact `f` and the limits used in Theorem 7.3.5.2.
- `GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections`: the square for a geometric
  morphism of ∞-topoi.
- `isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor`: the example
  `Γ : Shv(Y) ⟶ 𝒮`, with values in sheaves of spaces, and its instance
  `isLeftAdjointableSquare_sheafGlobalSections_sierpinski` for the Sierpiński space.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Left adjointable squares of categories -/

section Categories

variable {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]

/-- The component at `x` of the push-pull transformation is `k`, if the image of the unit at `x`
under `p` is the unit at `p x` followed by `q k`. -/
theorem pushPullTransform_app_eq_of_unit {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'} (adj : qL ⊣ q) (adj' : q'L ⊣ q')
    (η : q' ⋙ p ⟶ p' ⋙ q) (x : D') (k : qL.obj (p.obj x) ⟶ p'.obj (q'L.obj x))
    (h : p.map (adj'.unit.app x) ≫ η.app (q'L.obj x) = adj.unit.app (p.obj x) ≫ q.map k) :
    (pushPullTransform adj adj' η).app x = k := by
  rw [pushPullTransform_app, ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc]
  have hc := adj.counit.naturality k
  dsimp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at hc
  rw [hc]
  simp

/-- **Squares with vertical equivalences.** A square of categories whose vertical functors are
equivalences is left adjointable as soon as its horizontal functors have left adjoints. The
push-pull transformation is an iterated mate of the given isomorphism. -/
theorem isLeftAdjointable_of_isEquivalence_vertical {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D}
    {q : C ⥤ D} [p.IsEquivalence] [p'.IsEquivalence] {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ≅ p' ⋙ q) : IsLeftAdjointable η := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj adj', pushPullTransform_eq_mateEquiv_symm]
  let adj₃ : p ⊣ p.inv := p.asEquivalence.toAdjunction
  let adj₄ : p' ⊣ p'.inv := p'.asEquivalence.toAdjunction
  let α := mateEquiv adj₄ adj₃ (TwoSquare.mk q' p' p q η.hom)
  have : ∀ x, IsIso (α.app x) := by
    intro x
    simp only [α, mateEquiv_apply]
    infer_instance
  have : IsIso α := NatIso.isIso_of_isIso_app _
  rw [show TwoSquare.mk q' p' p q η.hom = (mateEquiv adj₄ adj₃).symm α from
    ((mateEquiv adj₄ adj₃).symm_apply_apply _).symm, iterated_mateEquiv_conjugateEquiv_symm]
  infer_instance

end Categories

/-! ### Composition with functors on full subcategories of functor categories -/

section Postcompose

variable {K C D : SSet.{u}} {P : ObjectProperty ((ihom K).obj C).HomotopyCategory}
  {Q : ObjectProperty ((ihom K).obj D).HomotopyCategory}

/-- Composition with `f : C ⟶ D` as a map of full subcategories of the functor categories, if it
carries the diagrams with property `P` to diagrams with property `Q`. -/
def fullSubcategoryPostcompose (f : C ⟶ D)
    (hf : ∀ F : K ⟶ C, P (HomotopyCategory.mk (functionSpaceVertexEquiv K C F)) →
      Q (HomotopyCategory.mk (functionSpaceVertexEquiv K D (F ≫ f)))) :
    (fullSubcategory ((ihom K).obj C) P : SSet.{u}) ⟶
      (fullSubcategory ((ihom K).obj D) Q : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory ((ihom K).obj C) P).ι ≫ (ihom K).map f) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hx : functionSpaceVertexEquiv K C ((functionSpaceVertexEquiv K C).symm x.val) = x.val :=
      Equiv.apply_symm_apply _ _
    have hP : P (HomotopyCategory.mk x.val) := (mem_fullSubcategory_obj_zero _ _).1 x.property
    change Q (HomotopyCategory.mk (((ihom K).map f).app (op ⦋0⦌) x.val))
    rw [← hx, functionSpaceVertexEquiv_post]
    exact hf _ (hx ▸ hP))

/-- `fullSubcategoryPostcompose f hf` is composition with `f` on the underlying diagrams. -/
@[reassoc (attr := simp)]
theorem fullSubcategoryPostcompose_ι (f : C ⟶ D)
    (hf : ∀ F : K ⟶ C, P (HomotopyCategory.mk (functionSpaceVertexEquiv K C F)) →
      Q (HomotopyCategory.mk (functionSpaceVertexEquiv K D (F ≫ f)))) :
    fullSubcategoryPostcompose f hf ≫ (fullSubcategory ((ihom K).obj D) Q).ι =
      (fullSubcategory ((ihom K).obj C) P).ι ≫ (ihom K).map f :=
  Subcomplex.lift_ι _ _

end Postcompose

/-! ### Preservation of the conditions of Theorem 7.3.5.2 and of sheaves -/

section Preservation

variable {X : Type u} [TopologicalSpace X] {C D : SSet.{u}}

/-- A left exact functor preserves conditions (1) and (2) of HTT Theorem 7.3.5.2. -/
theorem IsCompactOpenSheaf.comp_of_isLeftExact [QuasiSeparatedSpace X] {f : C ⟶ D}
    (hf : IsLeftExact f) {F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C} (hF : IsCompactOpenSheaf F₀) :
    IsCompactOpenSheaf (F₀ ≫ f) where
  isFinal_empty := hf.isFinal_image hF.isFinal_empty
  isPullback_union U V := by
    have h := hf.isLimitDiagram_postcomp (inferInstance : (Λ[2, 2] : SSet.{u}).Finite)
      (hF.isPullback_union U V)
    unfold IsPullbackSquare
    rwa [Category.assoc] at h

/-- A right adjoint preserves conditions (1) and (2) of HTT Theorem 7.3.5.2. -/
theorem IsCompactOpenSheaf.comp_of_isQuasicategoryLeftAdjoint [QuasiSeparatedSpace X]
    {f : C ⟶ D} {g : D ⟶ C} (adj : IsQuasicategoryLeftAdjoint f g)
    {F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ D} (hF : IsCompactOpenSheaf F₀) :
    IsCompactOpenSheaf (F₀ ≫ g) where
  isFinal_empty := adj.isFinal_map hF.isFinal_empty
  isPullback_union U V := by
    have h := adj.isLimitDiagram_comp _ (hF.isPullback_union U V)
    unfold IsPullbackSquare
    rwa [Category.assoc] at h

/-- A right adjoint preserves sheaves. -/
theorem IsSheaf.comp_of_isQuasicategoryLeftAdjoint {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) {F : nerve (Opens X)ᵒᵖ ⟶ D} (hF : IsSheaf F) :
    IsSheaf (F ≫ g) := fun U S hS ↦ by
  have h := adj.isLimitDiagram_comp _ (hF U S hS)
  rwa [Category.assoc] at h

end Preservation

/-! ### The global sections of sheaves and of compact-open sheaves -/

section SheafPostcompose

variable (X : Type u) [TopologicalSpace X]

/-- Composition with a right adjoint, as a map of sheaves. -/
def sheavesPostcompose {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) :
    (sheavesOfSpace X D : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
  fullSubcategoryPostcompose g fun F hF ↦ by
    change IsSheaf ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C (F ≫ g)))
    rw [Equiv.symm_apply_apply]
    exact ((mem_sheavesOfSpace_vertex F).1
      ((mem_fullSubcategory_obj_zero _ _).2 hF)).comp_of_isQuasicategoryLeftAdjoint adj

variable {X} in
/-- Composition with `g` commutes with the global sections. -/
theorem sheavesPostcompose_globalSections {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) :
    sheavesPostcompose X adj ≫ sheafGlobalSections X C = sheafGlobalSections X D ≫ g := by
  rw [sheafGlobalSections, sheafGlobalSections, sheafEvaluation, sheafEvaluation,
    sheavesPostcompose, fullSubcategoryPostcompose_ι_assoc, ihom_map_comp_evalAtVertex,
    Category.assoc]

end SheafPostcompose

section GlobalSections

variable (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]

/-- Composition with `f`, as a map of compact-open sheaves, if `f` preserves conditions (1) and (2)
of HTT Theorem 7.3.5.2. -/
def compactOpenSheavesPostcompose {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C, IsCompactOpenSheaf F₀ → IsCompactOpenSheaf (F₀ ≫ f)) :
    (compactOpenSheaves X C : SSet.{u}) ⟶ (compactOpenSheaves X D : SSet.{u}) :=
  fullSubcategoryPostcompose f fun F hF ↦ by
    change IsCompactOpenSheaf
      ((functionSpaceVertexEquiv _ D).symm (functionSpaceVertexEquiv _ D (F ≫ f)))
    rw [Equiv.symm_apply_apply]
    exact hf F ((mem_compactOpenSheaves_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF))

variable [CompactSpace X]

/-- The global sections `F ↦ F(X)` of a compact-open sheaf on a compact space. -/
def compactOpenGlobalSections (C : SSet.{u}) : (compactOpenSheaves X C : SSet.{u}) ⟶ C :=
  (compactOpenSheaves X C).ι ≫ evalAtVertex (posetOpVertex (⊤ : CompactOpen X)) C

variable {X}

/-- Composition with `f` commutes with the global sections. -/
theorem compactOpenSheavesPostcompose_globalSections {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C, IsCompactOpenSheaf F₀ → IsCompactOpenSheaf (F₀ ≫ f)) :
    compactOpenSheavesPostcompose X f hf ≫ compactOpenGlobalSections X D =
      compactOpenGlobalSections X C ≫ f := by
  rw [compactOpenGlobalSections, compactOpenGlobalSections, compactOpenSheavesPostcompose,
    fullSubcategoryPostcompose_ι_assoc, Category.assoc, ihom_map_comp_evalAtVertex]

end GlobalSections

/-! ### The square for compact-open sheaves -/

section CompactOpenSquare

/-- Two edges with the same underlying simplex and the same source agree in the homotopy category
up to the identification of their targets. -/
private theorem homMk_eq_homMk_comp_eqToHom {A : SSet.{u}} {x y y' : A _⦋0⦌} (e : Edge x y)
    (e' : Edge x y') (he : e.edge = e'.edge) :
    HomotopyCategory.homMk e = HomotopyCategory.homMk e' ≫
      eqToHom (congrArg HomotopyCategory.mk
        (e'.tgt_eq.symm.trans ((congrArg (A.δ 0) he).symm.trans e.tgt_eq))) := by
  obtain rfl : y = y' := e.tgt_eq.symm.trans ((congrArg (A.δ 0) he).trans e'.tgt_eq)
  rw [eqToHom_refl, Category.comp_id, Edge.ext he]

variable {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X] [CompactSpace X]
  {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

/-- **The square for compact-open sheaves.** Let `f ⊣ g` be an adjunction of ∞-categories with `f`
left exact, and let `X` be a compact quasi-separated space. Then the square
```
  Shv₀(X; D) --g--> Shv₀(X; C)
      |Γ               |Γ
      D  -----g----->  C
```
is left adjointable. Here `Shv₀(X; C)` is the full subcategory of `Fun(N(U₀(X))ᵒᵖ, C)` spanned by
the functors satisfying conditions (1) and (2) of HTT Theorem 7.3.5.2, and `Γ` is evaluation at
`X`. -/
theorem isLeftAdjointableSquare_compactOpenGlobalSections
    (adj : IsQuasicategoryLeftAdjoint f g) (hf : IsLeftExact f) :
    IsLeftAdjointableSquare (strictSquareIso (compactOpenSheavesPostcompose_globalSections
      (X := X) g fun _ h ↦ h.comp_of_isQuasicategoryLeftAdjoint adj)) := by
  let K := nerve (CompactOpen X)ᵒᵖ
  have : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory K C
  have : ((ihom K).obj D).Quasicategory := functorSimplicialSet_quasicategory K D
  have : (compactOpenSheaves X C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (compactOpenSheaves X D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  let hfK : ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C, IsCompactOpenSheaf F₀ →
      IsCompactOpenSheaf (F₀ ≫ f) := fun _ h ↦ h.comp_of_isLeftExact hf
  let hgK : ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ D, IsCompactOpenSheaf F₀ →
      IsCompactOpenSheaf (F₀ ≫ g) := fun _ h ↦ h.comp_of_isQuasicategoryLeftAdjoint adj
  let fK := compactOpenSheavesPostcompose X f hfK
  let gK := compactOpenSheavesPostcompose X g hgK
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 adj
  obtain ⟨a, ha⟩ := hη.hasPointwiseCounit.exists_adjunction
  obtain ⟨aK, haK⟩ := η.exists_adjunction_postcompose hη K
  let iC := (compactOpenSheaves X C).ι
  let iD := (compactOpenSheaves X D).ι
  have hiC := (isFullyFaithful_fullSubcategory_ι (compactOpenSheafObjects X C)).ordinary.some
  have hiD := (isFullyFaithful_fullSubcategory_ι (compactOpenSheafObjects X D)).ordinary.some
  let comm₁ : mapHomotopyCategory iC ⋙ mapHomotopyCategory ((ihom K).map f) ≅
      mapHomotopyCategory fK ⋙ mapHomotopyCategory iD :=
    eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg mapHomotopyCategory (fullSubcategoryPostcompose_ι f _).symm)).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  let comm₂ : mapHomotopyCategory iD ⋙ mapHomotopyCategory ((ihom K).map g) ≅
      mapHomotopyCategory gK ⋙ mapHomotopyCategory iC :=
    eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg mapHomotopyCategory (fullSubcategoryPostcompose_ι g _).symm)).trans
      (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  let a' := aK.restrictFullyFaithful hiC hiD comm₁ comm₂
  rw [IsLeftAdjointableSquare, isLeftAdjointable_iff_isIso_pushPullTransform a a',
    NatTrans.isIso_iff_isIso_app]
  intro x
  induction x using HomotopyCategory.rec with
  | mk w => ?_
  have hobj : f.app (op ⦋0⦌) ((compactOpenGlobalSections X C).app (op ⦋0⦌) w) =
      (compactOpenGlobalSections X D).app (op ⦋0⦌) (fK.app (op ⦋0⦌) w) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (compactOpenSheavesPostcompose_globalSections f hfK) (op ⦋0⦌)) w).symm
  let k : (mapHomotopyCategory f).obj ((mapHomotopyCategory (compactOpenGlobalSections X C)).obj
      (HomotopyCategory.mk w)) ⟶ (mapHomotopyCategory (compactOpenGlobalSections X D)).obj
      ((mapHomotopyCategory fK).obj (HomotopyCategory.mk w)) :=
    eqToHom (congrArg HomotopyCategory.mk hobj)
  rw [pushPullTransform_app_eq_of_unit a a' _ (HomotopyCategory.mk w) k]
  · exact (eqToIso (congrArg HomotopyCategory.mk hobj)).isIso_hom
  obtain ⟨e₀, he₀⟩ := exists_edge_of_homotopyCategory_hom (a'.unit.app (HomotopyCategory.mk w))
  let e' : Edge w (gK.app (op ⦋0⦌) (fK.app (op ⦋0⦌) w)) := e₀
  have he' : HomotopyCategory.homMk e' = a'.unit.app (HomotopyCategory.mk w) := he₀
  clear_value e'
  clear he₀ e₀
  have hι := Adjunction.map_restrictFullyFaithful_unit_app aK hiC hiD comm₁ comm₂
    (HomotopyCategory.mk w)
  rw [← he'] at hι ⊢
  have hc₁ : comm₁.hom.app (HomotopyCategory.mk w) = 𝟙 _ := by
    simp only [comm₁, eqToIso.hom, eqToHom_app]
    rfl
  have hc₂ : comm₂.hom.app ((mapHomotopyCategory fK).obj (HomotopyCategory.mk w)) = 𝟙 _ := by
    simp only [comm₂, eqToIso.hom, eqToHom_app]
    rfl
  rw [hc₁, hc₂] at hι
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hι
  erw [haK (iC.app (op ⦋0⦌) w)] at hι
  let ev := evalAtVertex (posetOpVertex (⊤ : CompactOpen X)) C
  have hev : HomotopyCategory.homMk (e'.map (compactOpenGlobalSections X C)) =
      HomotopyCategory.homMk (((η.postcompose K).component (iC.app (op ⦋0⦌) w)).map ev) :=
    congrArg (mapHomotopyCategory ev).map hι
  rw [homMk_eq_homMk_comp_eqToHom _ _ (η.postcompose_component (iC.app (op ⦋0⦌) w) _)] at hev
  change HomotopyCategory.homMk (e'.map (compactOpenGlobalSections X C)) ≫ _ = _
  rw [hev]
  erw [ha]
  simp only [k, strictSquareIso, eqToIso.hom, eqToHom_app]
  erw [Category.assoc, eqToHom_trans]

end CompactOpenSquare

/-! ### Pasting strictly commutative squares -/

section Pasting

variable {C' D' C D : Type*} [Category* C'] [Category* D'] [Category* C] [Category* D]

/-- Left adjointability is invariant under replacing the vertical functors by equal ones. -/
theorem isLeftAdjointable_of_eq {p' p'₂ : C' ⥤ C} {q' : C' ⥤ D'} {p p₂ : D' ⥤ D} {q : C ⥤ D}
    (hp : p = p₂) (hp' : p' = p'₂) {η : q' ⋙ p ≅ p' ⋙ q} {η₂ : q' ⋙ p₂ ≅ p'₂ ⋙ q}
    (hη : ∀ x, η₂.hom.app x = eqToHom (by rw [hp]) ≫ η.hom.app x ≫ eqToHom (by rw [hp']))
    (h : IsLeftAdjointable η) : IsLeftAdjointable η₂ := by
  subst hp hp'
  obtain rfl : η₂ = η := by
    ext x
    simpa using hη x
  exact h

variable {C'' D'' C' D' C D : SSet.{u}}

/-- **Pasting strictly commutative squares of ∞-categories.** If the squares
```
  C'' --q''--> D''
   |p'₁         |p₁
  C'  --q'-->  D'
   |p'₂         |p₂
  C   --q-->   D
```
commute strictly and are left adjointable, then so is the outer rectangle. -/
theorem isLeftAdjointableSquare_paste_strict {p'₁ : C'' ⟶ C'} {p₁ : D'' ⟶ D'} {q'' : C'' ⟶ D''}
    {q' : C' ⟶ D'} {p'₂ : C' ⟶ C} {p₂ : D' ⟶ D} {q : C ⟶ D} (h₁ : q'' ≫ p₁ = p'₁ ≫ q')
    (h₂ : q' ≫ p₂ = p'₂ ≫ q) (H₁ : IsLeftAdjointableSquare (strictSquareIso h₁))
    (H₂ : IsLeftAdjointableSquare (strictSquareIso h₂)) :
    IsLeftAdjointableSquare (strictSquareIso (show q'' ≫ p₁ ≫ p₂ = (p'₁ ≫ p'₂) ≫ q by
      rw [reassoc_of% h₁, h₂, Category.assoc])) := by
  have hcomp {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
      mapHomotopyCategory f ⋙ mapHomotopyCategory g = mapHomotopyCategory (f ≫ g) :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)).symm
  refine isLeftAdjointable_of_eq (hcomp p₁ p₂) (hcomp p'₁ p'₂) (fun x ↦ ?_)
    (isLeftAdjointable_paste_horizontal _ _ H₁ H₂)
  simp [strictSquareIso, eqToHom_map]

/-- Left adjointability of a strictly commutative square only depends on the maps. -/
theorem isLeftAdjointableSquare_strict_congr {p' p'₂ : C' ⟶ C} {q' : C' ⟶ D'} {p p₂ : D' ⟶ D}
    {q : C ⟶ D} (hp : p = p₂) (hp' : p' = p'₂) (h : q' ≫ p = p' ≫ q)
    (H : IsLeftAdjointableSquare (strictSquareIso h)) :
    IsLeftAdjointableSquare (strictSquareIso (show q' ≫ p₂ = p'₂ ≫ q by rw [← hp, ← hp', h])) := by
  subst hp hp'
  exact H

end Pasting

/-! ### The square for sheaves -/

section SheafSquare

variable {X : Type u} [TopologicalSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]
  {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}

/-- Restriction to compact open subsets commutes with composition with a right adjoint. -/
theorem sheavesPostcompose_coherentSheafRestriction (adj : IsQuasicategoryLeftAdjoint f g) :
    sheavesPostcompose X adj ≫ coherentSheafRestriction X C =
      coherentSheafRestriction X D ≫
        compactOpenSheavesPostcompose X g fun _ h ↦ h.comp_of_isQuasicategoryLeftAdjoint adj := by
  apply (cancel_mono (compactOpenSheaves X C).ι).1
  rw [Category.assoc, Category.assoc, coherentSheafRestriction_ι, compactOpenSheavesPostcompose,
    fullSubcategoryPostcompose_ι, coherentSheafRestriction_ι_assoc, sheavesPostcompose,
    fullSubcategoryPostcompose_ι_assoc, (pre _).naturality]

/-- On a compact space, the global sections of a sheaf are those of its restriction to compact open
subsets. -/
theorem coherentSheafRestriction_compactOpenGlobalSections [CompactSpace X] (C : SSet.{u})
    [C.Quasicategory] :
    coherentSheafRestriction X C ≫ compactOpenGlobalSections X C = sheafGlobalSections X C := by
  have h : (compactOpensInclusion X).app (op ⦋0⦌) (posetOpVertex (⊤ : CompactOpen X)) =
      posetOpVertex (⊤ : Opens X) := by
    apply nerveEquiv.injective
    rfl
  rw [compactOpenGlobalSections, coherentSheafRestriction_ι_assoc, evalAtVertex_pre, h]
  rfl

/-- **The square for sheaves on a coherent space.** Let `X` be a coherent topological space, let
`f ⊣ g` be an adjunction of ∞-categories with `f` left exact, and suppose that `C` and `D` admit the
limits used in HTT Theorem 7.3.5.2 (for instance, all small limits). Then the square
```
  Shv(X; D) --g--> Shv(X; C)
      |Γ               |Γ
      D  -----g----->  C
```
is left adjointable (HTT Definition 7.3.1.2): the canonical map `f Γ ⟶ Γ f'` is an equivalence,
where `f'` is the left adjoint of composition with `g` on sheaves. -/
theorem isLeftAdjointableSquare_sheafGlobalSections [CompactSpace X]
    (adj : IsQuasicategoryLeftAdjoint f g) (hf : IsLeftExact f)
    (hLimC : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌) (d : rightCommaLink (compactOpenProperty X) y ⟶ C),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c)
    (hLimD : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌) (d : rightCommaLink (compactOpenProperty X) y ⟶ D),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X) adj)) := by
  have : (compactOpenSheaves X C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (compactOpenSheaves X D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (sheavesOfSpace X C : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (sheavesOfSpace X D : SSet.{u}).Quasicategory := fullSubcategory_quasicategory _
  have : (mapHomotopyCategory (coherentSheafRestriction X C)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_coherentSheafRestriction X C hLimC)
  have : (mapHomotopyCategory (coherentSheafRestriction X D)).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_coherentSheafRestriction X D hLimD)
  have hS := isLeftAdjointableSquare_compactOpenGlobalSections (X := X) adj hf
  obtain ⟨-, q'L, -, a', -⟩ := (id hS : IsLeftAdjointable _)
  have h₀ := sheavesPostcompose_coherentSheafRestriction (X := X) adj
  let RC := mapHomotopyCategory (coherentSheafRestriction X C)
  have : (mapHomotopyCategory (compactOpenSheavesPostcompose X g
      fun _ h ↦ h.comp_of_isQuasicategoryLeftAdjoint adj)).IsRightAdjoint := ⟨_, ⟨a'⟩⟩
  let e : mapHomotopyCategory (coherentSheafRestriction X D) ⋙
      mapHomotopyCategory (compactOpenSheavesPostcompose X g
        fun _ h ↦ h.comp_of_isQuasicategoryLeftAdjoint adj) ⋙ RC.inv ≅
      mapHomotopyCategory (sheavesPostcompose X adj) :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (strictSquareIso h₀).symm _ ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ RC.asEquivalence.unitIso.symm ≪≫
      Functor.rightUnitor _
  have : (mapHomotopyCategory (sheavesPostcompose X adj)).IsRightAdjoint :=
    Functor.isRightAdjoint_of_iso e
  have hT : IsLeftAdjointableSquare (strictSquareIso h₀) :=
    isLeftAdjointable_of_isEquivalence_vertical a' (Adjunction.ofIsRightAdjoint _) _
  exact isLeftAdjointableSquare_strict_congr (coherentSheafRestriction_compactOpenGlobalSections C)
    (coherentSheafRestriction_compactOpenGlobalSections D) _
    (isLeftAdjointableSquare_paste_strict _ _ hT
      (isLeftAdjointableSquare_compactOpenGlobalSections (X := X) adj hf))

end SheafSquare

/-! ### Geometric morphisms -/

/-- **HTT Corollary 7.3.5.3, the base change square.** Let `X` be a coherent topological space and
let `φ : 𝒴'' ⟶ 𝒴'` be a geometric morphism of ∞-topoi which admit the limits used in HTT Theorem
7.3.5.2. Then the square
```
  Shv(X; 𝒴'') --φ_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----φ_*----->  𝒴'
```
is left adjointable. By HTT Theorem 7.3.3.9 this is the left square of every Cartesian rectangle
over `Γ : Shv(X) ⟶ 𝒮`, so this is the content of Corollary 7.3.5.3. -/
theorem GeometricMorphism.isLeftAdjointableSquare_sheafGlobalSections.{v}
    {Y'' Y' : SSet.{max (u + 1) v}} (φ : GeometricMorphism.{u, v} Y'' Y')
    {X : Type (max (u + 1) v)} [TopologicalSpace X] [CompactSpace X] [QuasiSeparatedSpace X]
    [PrespectralSpace X]
    (hLim'' : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌) (d : rightCommaLink (compactOpenProperty X) y ⟶ Y''),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c)
    (hLim' : ∀ (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌) (d : rightCommaLink (compactOpenProperty X) y ⟶ Y'),
      ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c) :
    IsLeftAdjointableSquare (strictSquareIso
      (sheavesPostcompose_globalSections (X := X) φ.adjunction)) := by
  have := φ.sourceTopos.quasicategory
  have := φ.targetTopos.quasicategory
  exact HigherToposTheory.isLeftAdjointableSquare_sheafGlobalSections φ.adjunction φ.leftExact
    hLim' hLim''

/-! ### Sheaves of spaces -/

section Spaces

variable {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} (CompactOpen X)]

/-- The limits used in HTT Theorem 7.3.5.2 exist in an ∞-category with limits of small diagrams,
if `X` has a small set of compact open subsets. -/
theorem exists_compactOpenLimit_of_small {C : SSet.{u + 1}}
    (hC : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ C),
      ∃ q : simplicialLeftCone K ⟶ C, simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q)
    (y : (nerve (Opens X)ᵒᵖ) _⦋0⦌) (d : rightCommaLink (compactOpenProperty X) y ⟶ C) :
    ∃ c : (simplicialOvercategory d) _⦋0⦌, IsInfinityLimit d c := by
  obtain ⟨U, rfl⟩ := nerveVertex_surjective y
  let Q := fun W : Opens X ↦ IsCompact (W : Set X)
  let e := posetRightCommaIso Q U.unop
  have : Small.{u} (posetSubBelow Q U.unop) :=
    small_of_injective (f := fun W ↦ (⟨W.1, W.2.2⟩ : CompactOpen X)) fun _ _ h ↦
      Subtype.ext (congrArg (fun V : CompactOpen X ↦ V.1) h)
  have : FunctorToTypes.Small.{u} (nerve (posetSubBelow Q U.unop)ᵒᵖ) := small_nerve_op
  have : FunctorToTypes.Small.{u} (rightCommaLink (compactOpenProperty X) (nerveVertex U)) :=
    fun n ↦ small_of_injective (f := e.inv.app n) ((mono_iff_injective _).1 inferInstance)
  obtain ⟨q, hq, hlim⟩ := hC d
  refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
  rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]

variable [CompactSpace X] [QuasiSeparatedSpace X] [PrespectralSpace X]

/-- **Example: base change along the global sections of a space.** Let `X` be a coherent space
with a small set of compact open subsets and let `Y` be a small space. The geometric morphism
`Γ : Shv(Y) ⟶ 𝒮`, with the constant sheaf functor as inverse image, gives the left adjointable
square
```
  Shv(X; Shv(Y)) --Γ--> Shv(X; 𝒮)
        |Γ                  |Γ
      Shv(Y)  -----Γ----->  𝒮
```
-/
theorem isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor (Y : Type (u + 1))
    [TopologicalSpace Y] [Small.{u} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections (X := X)
      (constantSheafFunctor_isLeftAdjoint Y))) := by
  have : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have hS {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (p : K ⟶ spaces.{u}) :
      ∃ q : simplicialLeftCone K ⟶ spaces.{u},
        simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q :=
    (exists_limitDiagram_spaces p).imp fun _ h ↦ ⟨h.1, h.2.2⟩
  exact isLeftAdjointableSquare_sheafGlobalSections _ (isLeftExact_constantSheafFunctor Y)
    (exists_compactOpenLimit_of_small hS)
    (exists_compactOpenLimit_of_small fun p ↦
      (exists_limitDiagram_sheavesOfSpace p fun _ ↦ hS _).imp fun _ h ↦ ⟨h.1, h.2.1⟩)

/-- **Example: the Sierpiński space.** The Sierpiński space `Prop` is coherent but not Hausdorff, so
HTT Corollary 7.3.4.11 does not apply to it. For every small space `Y` the square of the theorem
above is left adjointable for `X = Prop`. -/
theorem isLeftAdjointableSquare_sheafGlobalSections_sierpinski (Y : Type (u + 1))
    [TopologicalSpace Y] [Small.{u} Y] :
    IsLeftAdjointableSquare (strictSquareIso (sheavesPostcompose_globalSections
      (X := ULift.{u + 1} Prop) (constantSheafFunctor_isLeftAdjoint Y))) :=
  isLeftAdjointableSquare_sheafGlobalSections_constantSheafFunctor Y

end Spaces

end

end HigherToposTheory
