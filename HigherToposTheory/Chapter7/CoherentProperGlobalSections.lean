module

public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter7.CoherentGlobalSections
public import HigherToposTheory.Chapter7.LeftAdjointableReflections

import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories

/-!
# Global sections on a coherent space and base change

Let `X` be a coherent topological space. HTT Corollary 7.3.5.3 states that the global sections
functor `Γ : Shv(X) ⟶ 𝒮` is a proper map of ∞-topoi. Its proof is that of Corollary 7.3.4.11 with
Theorem 7.3.5.2 in place of Corollary 7.3.4.10. Given Theorem 7.3.3.9, which identifies the fibre
product `Shv(X) ×_𝒮 𝒴` with `Shv(X; 𝒴)`, the corollary amounts to the following statement, which
we prove here: for every geometric morphism `f_* : 𝒴'' ⟶ 𝒴'`, the square
```
  Shv(X; 𝒴'') --f_*--> Shv(X; 𝒴')
      |Γ                   |Γ
      𝒴''  -----f_*----->  𝒴'
```
is left adjointable (HTT Definition 7.3.1.2).

## Proof

By Theorem 7.3.5.2 the restriction `Shv(X; C) ⟶ Shv₀(X; C)` to functors on the compact open subsets
satisfying conditions (1) and (2) of that theorem is an equivalence. These conditions concern a
final object and pullback squares, so they are preserved both by `f_*` and by the left exact inverse
image `f^*`. On `Fun(N(U₀(X))ᵒᵖ, C)` composition with `f^*` is left adjoint to composition with
`f_*`, and the unit is composition with the unit of `f^* ⊣ f_*`
(`AdjunctionUnitTransformation.exists_adjunction_postcompose`). This restricts to `Shv₀`. As `X` is
compact, `Γ` is evaluation at the compact open set `X`, so `Γ` carries the unit at `F` to the unit at
`F(X)`. The push-pull transformation `f^* Γ ⟶ Γ f^*` is then given by the triangle identity, and is
an isomorphism. Finally, a square whose vertical functors are equivalences is left adjointable,
and left adjointable squares can be pasted.

## Main results

- `isLeftAdjointable_of_isEquivalence_vertical`: a square of categories whose vertical functors are
  equivalences and whose horizontal functors have left adjoints is left adjointable.
- `compactOpenSheavesPostcompose` and `sheavesPostcompose`: composition with a functor preserving the
  relevant limits, on `Shv₀(X; C)` and on `Shv(X; C)`.
- `isLeftAdjointableSquare_compactOpenGlobalSections`: the square for `Shv₀`.
- `isLeftAdjointableSquare_sheafGlobalSections`: the square for `Shv`, for an adjunction
  `f^* ⊣ f_*` between quasicategories with the limits of Theorem 7.3.5.2 and left exact `f^*`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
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
    (fullSubcategory ((ihom K).obj C) P : SSet.{u}) ⟶ (fullSubcategory ((ihom K).obj D) Q : SSet.{u}) :=
  Subcomplex.lift ((fullSubcategory ((ihom K).obj C) P).ι ≫ (ihom K).map f) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hx : functionSpaceVertexEquiv K C ((functionSpaceVertexEquiv K C).symm x.val) = x.val :=
      Equiv.apply_symm_apply _ _
    have hP : P (HomotopyCategory.mk x.val) := (mem_fullSubcategory_obj_zero _ _).1 x.property
    change Q (HomotopyCategory.mk (((ihom K).map f).app (op ⦋0⦌) x.val))
    rw [← hx, functionSpaceVertexEquiv_post]
    exact hf _ (hx ▸ hP))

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

section GlobalSections

variable (X : Type u) [TopologicalSpace X] [QuasiSeparatedSpace X]

/-- Composition with a right adjoint, as a map of sheaves. -/
def sheavesPostcompose {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) :
    (sheavesOfSpace X D : SSet.{u}) ⟶ (sheavesOfSpace X C : SSet.{u}) :=
  fullSubcategoryPostcompose g fun F hF ↦ by
    change IsSheaf ((functionSpaceVertexEquiv _ C).symm (functionSpaceVertexEquiv _ C (F ≫ g)))
    rw [Equiv.symm_apply_apply]
    exact ((mem_sheavesOfSpace_vertex F).1 ((mem_fullSubcategory_obj_zero _ _).2 hF)).comp_of_isQuasicategoryLeftAdjoint adj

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

theorem compactOpenSheavesPostcompose_globalSections {C D : SSet.{u}} (f : C ⟶ D)
    (hf : ∀ F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ C, IsCompactOpenSheaf F₀ → IsCompactOpenSheaf (F₀ ≫ f)) :
    compactOpenSheavesPostcompose X f hf ≫ compactOpenGlobalSections X D =
      compactOpenGlobalSections X C ≫ f := by
  rw [compactOpenGlobalSections, compactOpenGlobalSections, compactOpenSheavesPostcompose,
    fullSubcategoryPostcompose_ι_assoc, Category.assoc, ihom_map_comp_evalAtVertex]

omit [QuasiSeparatedSpace X] [CompactSpace X] in
theorem sheavesPostcompose_globalSections {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (adj : IsQuasicategoryLeftAdjoint f g) :
    sheavesPostcompose X adj ≫ sheafGlobalSections X C = sheafGlobalSections X D ≫ g := by
  rw [sheafGlobalSections, sheafGlobalSections, sheafEvaluation, sheafEvaluation,
    sheavesPostcompose, fullSubcategoryPostcompose_ι_assoc, ihom_map_comp_evalAtVertex,
    Category.assoc]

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

end

end HigherToposTheory
