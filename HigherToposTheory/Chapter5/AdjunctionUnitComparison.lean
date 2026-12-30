module

public import HigherToposTheory.Chapter5.AdjunctionUnitComposition
public import HigherToposTheory.Chapter5.ExponentialAdjunctions
public import HigherToposTheory.Chapter6.AdjunctionCounits

import all HigherToposTheory.Chapter1.SimplicialExponentialHomotopy
import all HigherToposTheory.Chapter6.AdjunctionCounits
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import HigherToposTheory.Chapter5.FactorizationHelpers
public import HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Units in the homotopy category of functors

Let `η` be a unit for `f : C ⟶ D` and `g : D ⟶ C`
([HTT Proposition 5.2.2.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=361)). We work in
the homotopy category `ho Fun(K, Y)` of a functor ∞-category. A natural transformation `H` from
`a` to `b` has a class `natTransHom H` there, and whiskering by a functor on either side is a
functor of homotopy categories (`natTransWhiskerRight`, `natTransWhiskerLeft`).

The whiskered unit `a ∘ η` is universal: for every `a : K ⟶ C` and `b : K ⟶ D`, the map
`φ ↦ (a ∘ η) ≫ g ∘ φ` from morphisms `f ∘ a ⟶ b` of `ho Fun(K, D)` to morphisms `a ⟶ g ∘ b` of
`ho Fun(K, C)` is bijective (`AdjunctionUnitTransformation.IsUnit.bijective_natTransWhiskerRight`).
This is the dual form of the uniqueness of adjoints in
[HTT Remark 5.2.2.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=358), compatible with
units. In particular, if `f'` is another functor with a transformation `η'` from the identity to
`f' ≫ g`, there is a unique morphism `φ : f ⟶ f'` of `ho Fun(C, D)` with `η ≫ g ∘ φ = η'`
(`AdjunctionUnitTransformation.IsUnit.existsUnique_comparison`). This is the canonical comparison
of `f` and `f'`. If `η'` is also a unit, then `φ` is an isomorphism
(`AdjunctionUnitTransformation.IsUnit.isIso_comparison`).

Composite units (HTT Proposition 5.2.2.6) are compared in `ho Fun(C, C)` by
`AdjunctionUnitTransformation.IsUnit.exists_natTransHom_comp`.
-/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd)
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (simplicialHomotopyOfCylinder
  exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (compStruct_of_homMk_comp_eq)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Natural transformations in the homotopy category of functors -/

section Classes

variable {K L Y Z : SSet.{u}}

/-- A functor `f : K ⟶ Y` as an object of the homotopy category of `Fun(K, Y)`. -/
abbrev functorHomotopyObj (f : K ⟶ Y) : ((ihom K).obj Y).HomotopyCategory :=
  HomotopyCategory.mk (SSet.functionSpaceVertexEquiv K Y f)

/-- The edge of `Fun(K, Y)` given by a natural transformation. -/
private def natTransEdge {f g : K ⟶ Y} (H : SSet.Homotopy f g) :
    Edge (SSet.functionSpaceVertexEquiv K Y f) (SSet.functionSpaceVertexEquiv K Y g) :=
  Edge.mk (SSet.yonedaEquiv (curry H.h))
    ((((functorSimplicialSetEdgeEquiv f g).symm H).src_eq).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K Y f))
    ((((functorSimplicialSetEdgeEquiv f g).symm H).tgt_eq).trans
      (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K Y g))

/-- The class of a natural transformation `H` from `f` to `g` in the homotopy category of
`Fun(K, Y)`. -/
def natTransHom {f g : K ⟶ Y} (H : SSet.Homotopy f g) :
    functorHomotopyObj f ⟶ functorHomotopyObj g :=
  homMk (natTransEdge H)

/-- Every morphism of the homotopy category of `Fun(K, Y)` is the class of a natural
transformation. -/
theorem exists_natTransHom_eq [Y.Quasicategory] {f g : K ⟶ Y}
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) : ∃ H : SSet.Homotopy f g,
      natTransHom H = φ := by
  have := functorSimplicialSet_quasicategory K Y
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom φ
  let e' : Edge ((functorSimplicialSetVertexEquiv K Y).symm f)
      ((functorSimplicialSetVertexEquiv K Y).symm g) :=
    Edge.mk e.edge
      (e.src_eq.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K Y f).symm)
      (e.tgt_eq.trans (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv K Y g).symm)
  refine ⟨functorSimplicialSetEdgeEquiv f g e', Eq.trans ?_ he⟩
  refine congrArg homMk (Edge.ext ?_)
  exact congrArg Edge.edge ((functorSimplicialSetEdgeEquiv f g).symm_apply_apply e')

/-- Transformations with the same cylinder have the same class. -/
theorem natTransHom_congr {f g : K ⟶ Y} {H H' : SSet.Homotopy f g} (h : H.h = H'.h) :
    natTransHom H = natTransHom H' :=
  congrArg natTransHom (SSet.RelativeMorphism.Homotopy.ext h)

/-- A composite of classes in the homotopy category of `Fun(K, Y)` is a composite of the
components at every vertex. -/
theorem homMk_homEdge_comp_of_natTransHom_comp [Y.Quasicategory] {f g h : K ⟶ Y}
    {H₁ : SSet.Homotopy f g} {H₂ : SSet.Homotopy g h} {H₃ : SSet.Homotopy f h}
    (w : natTransHom H₁ ≫ natTransHom H₂ = natTransHom H₃) (x : K _⦋0⦌) :
    homMk (SliceClassification.homEdge H₁ x) ≫ homMk (SliceClassification.homEdge H₂ x) =
      homMk (SliceClassification.homEdge H₃ x) := by
  obtain ⟨t⟩ := compStruct_of_homMk_comp_eq w
  exact SliceClassification.nonempty_compStruct_homEdge (H₁ := H₁) (H₂ := H₂) (H₃ := H₃) t x

/-- Classes of edges with the same underlying simplex agree up to the identifications of their
endpoints. -/
private theorem eqToHom_homMk_eqToHom {X : SSet.{u}} {a b a' b' : X _⦋0⦌} (e : Edge a b)
    (e' : Edge a' b') (h : e.edge = e'.edge) (ha : HomotopyCategory.mk a' = HomotopyCategory.mk a)
    (hb : HomotopyCategory.mk b = HomotopyCategory.mk b') :
    eqToHom ha ≫ homMk e ≫ eqToHom hb = homMk e' := by
  obtain rfl : a = a' := e.src_eq.symm.trans ((congrArg (X.δ 1) h).trans e'.src_eq)
  obtain rfl : b = b' := e.tgt_eq.symm.trans ((congrArg (X.δ 0) h).trans e'.tgt_eq)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext h]

/-- Postcomposition sends the vertex of `f` to the vertex of `f ≫ k`. -/
theorem functorHomotopyObj_post (f : K ⟶ Y) (k : Y ⟶ Z) :
    (mapHomotopyCategory ((ihom K).map k)).obj (functorHomotopyObj f) =
      functorHomotopyObj (f ≫ k) := by
  rw [functorHomotopyObj, functorHomotopyObj, SSet.mapHomotopyCategory_obj_mk,
    functionSpaceVertexEquiv_post]

/-- Restriction sends the vertex of `f` to the vertex of `k ≫ f`. -/
theorem functorHomotopyObj_pre (k : L ⟶ K) (f : K ⟶ Y) :
    (mapHomotopyCategory ((pre k).app Y)).obj (functorHomotopyObj f) =
      functorHomotopyObj (k ≫ f) := by
  rw [functorHomotopyObj, functorHomotopyObj, SSet.mapHomotopyCategory_obj_mk,
    functionSpaceVertexEquiv_pre]

/-- Composition with `k : Y ⟶ Z` on morphisms of the homotopy category of functors. The
equations `hf` and `hg` identify the composites with given functors. -/
def natTransWhiskerRight (k : Y ⟶ Z) {f g : K ⟶ Y} {f' g' : K ⟶ Z} (hf : f ≫ k = f')
    (hg : g ≫ k = g') (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    functorHomotopyObj f' ⟶ functorHomotopyObj g' :=
  eqToHom ((congrArg functorHomotopyObj hf).symm.trans (functorHomotopyObj_post f k).symm) ≫
    (mapHomotopyCategory ((ihom K).map k)).map φ ≫
      eqToHom ((functorHomotopyObj_post g k).trans (congrArg functorHomotopyObj hg))

/-- Restriction along `k : L ⟶ K` on morphisms of the homotopy category of functors. -/
def natTransWhiskerLeft (k : L ⟶ K) {f g : K ⟶ Y} {f' g' : L ⟶ Y} (hf : k ≫ f = f')
    (hg : k ≫ g = g') (φ : functorHomotopyObj f ⟶ functorHomotopyObj g) :
    functorHomotopyObj f' ⟶ functorHomotopyObj g' :=
  eqToHom ((congrArg functorHomotopyObj hf).symm.trans (functorHomotopyObj_pre k f).symm) ≫
    (mapHomotopyCategory ((pre k).app Y)).map φ ≫
      eqToHom ((functorHomotopyObj_pre k g).trans (congrArg functorHomotopyObj hg))

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem natTransWhiskerRight_id (k : Y ⟶ Z) {f : K ⟶ Y} {f' : K ⟶ Z} (hf : f ≫ k = f') :
    natTransWhiskerRight k hf hf (𝟙 _) = 𝟙 _ := by
  simp [natTransWhiskerRight]

set_option backward.isDefEq.respectTransparency false in
theorem natTransWhiskerRight_comp (k : Y ⟶ Z) {f g h : K ⟶ Y} {f' g' h' : K ⟶ Z}
    (hf : f ≫ k = f') (hg : g ≫ k = g') (hh : h ≫ k = h')
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g)
    (ψ : functorHomotopyObj g ⟶ functorHomotopyObj h) :
    natTransWhiskerRight k hf hh (φ ≫ ψ) =
      natTransWhiskerRight k hf hg φ ≫ natTransWhiskerRight k hg hh ψ := by
  simp [natTransWhiskerRight]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem natTransWhiskerLeft_id (k : L ⟶ K) {f : K ⟶ Y} {f' : L ⟶ Y} (hf : k ≫ f = f') :
    natTransWhiskerLeft k hf hf (𝟙 _) = 𝟙 _ := by
  simp [natTransWhiskerLeft]

set_option backward.isDefEq.respectTransparency false in
theorem natTransWhiskerLeft_comp (k : L ⟶ K) {f g h : K ⟶ Y} {f' g' h' : L ⟶ Y}
    (hf : k ≫ f = f') (hg : k ≫ g = g') (hh : k ≫ h = h')
    (φ : functorHomotopyObj f ⟶ functorHomotopyObj g)
    (ψ : functorHomotopyObj g ⟶ functorHomotopyObj h) :
    natTransWhiskerLeft k hf hh (φ ≫ ψ) =
      natTransWhiskerLeft k hf hg φ ≫ natTransWhiskerLeft k hg hh ψ := by
  simp [natTransWhiskerLeft]

/-- Whiskering on the right is composition of the cylinder with the functor. -/
theorem natTransWhiskerRight_natTransHom (k : Y ⟶ Z) {f g : K ⟶ Y} {f' g' : K ⟶ Z}
    (hf : f ≫ k = f') (hg : g ≫ k = g') (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (h : H'.h = H.h ≫ k) :
    natTransWhiskerRight k hf hg (natTransHom H) = natTransHom H' := by
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  change ((ihom K).map k).app (op ⦋1⦌) (SSet.yonedaEquiv (curry H.h)) =
    SSet.yonedaEquiv (curry H'.h)
  rw [h, curry_natural_right, SSet.yonedaEquiv_comp]

/-- Whiskering on the left is restriction of the cylinder along the functor. -/
theorem natTransWhiskerLeft_natTransHom (k : L ⟶ K) {f g : K ⟶ Y} {f' g' : L ⟶ Y}
    (hf : k ≫ f = f') (hg : k ≫ g = g') (H : SSet.Homotopy f g) (H' : SSet.Homotopy f' g')
    (h : H'.h = k ▷ (Δ[1] : SSet.{u}) ≫ H.h) :
    natTransWhiskerLeft k hf hg (natTransHom H) = natTransHom H' := by
  refine eqToHom_homMk_eqToHom _ _ ?_ _ _
  change ((pre k).app Y).app (op ⦋1⦌) (SSet.yonedaEquiv (curry H.h)) =
    SSet.yonedaEquiv (curry H'.h)
  rw [h, ← curry_pre_app, SSet.yonedaEquiv_comp]

/-- **Strict interchange.** Let `i : A ⟶ C`, and let `θ` be a transformation of functors
`A ⟶ A` whose composite with `i` is the restriction along `i` of a transformation `H` of functors
`C ⟶ C`. Then whiskering the class of `θ` by `i` on the right gives the class of `H` whiskered by
`i` on the left. This applies to restricted units
(`AdjunctionUnitTransformation.exists_restrict_fullSubcategories`). -/
theorem natTransWhiskerRight_eq_natTransWhiskerLeft {A C : SSet.{u}} (i : A ⟶ C)
    {k₁ k₂ : A ⟶ A} {a b : C ⟶ C} (θ : SSet.Homotopy k₁ k₂) (H : SSet.Homotopy a b)
    (hθ : θ.h ≫ i = i ▷ (Δ[1] : SSet.{u}) ≫ H.h) (h₁ : k₁ ≫ i = i ≫ a) (h₂ : k₂ ≫ i = i ≫ b) :
    natTransWhiskerRight i h₁ h₂ (natTransHom θ) = natTransWhiskerLeft i rfl rfl (natTransHom H) :=
  (natTransWhiskerRight_natTransHom i h₁ h₂ θ (SliceClassification.homotopyPrecomp i H)
    hθ.symm).trans
      (natTransWhiskerLeft_natTransHom i rfl rfl H (SliceClassification.homotopyPrecomp i H) rfl).symm

end Classes

/-! ### Universality of whiskered units -/

section Units

variable {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}

/-- The component of the transformation `ηᴷ` of `Fun(K, C)` at the vertex of `a` is the
restriction of `η` along `a`. -/
private theorem postcompose_component_edge (η : AdjunctionUnitTransformation f g) {K : SSet.{u}}
    (a : K ⟶ C) :
    ((η.postcompose K).component (SSet.functionSpaceVertexEquiv K C a)).edge =
      SSet.yonedaEquiv (curry (a ▷ (Δ[1] : SSet.{u}) ≫ η.h)) := by
  apply SSet.yonedaEquiv.symm.injective
  refine ((η.postcompose K).component_yoneda _).trans ?_
  rw [Equiv.symm_apply_apply]
  let E := (ihom K).obj C
  change IntervalCorrespondence.intervalEdge _ ≫ curry
    (lift (lift (keepSource K E) (keepMap K E) ≫ (ihom.ev K).app C) (keepParameter K E) ≫ η.h) = _
  rw [← curry_natural_left, ← Category.assoc]
  congr 2

variable [C.Quasicategory] [D.Quasicategory]

/-- **Whiskered units are universal.** Let `η` be the unit of an adjunction between `f` and `g`.
For functors `a : K ⟶ C` and `b : K ⟶ D`, let `ηa` be the restriction of `η` along `a`, a
transformation from `a` to `fa ≫ g` where `fa = a ≫ f`. Then the map `φ ↦ ηa ≫ g ∘ φ` from
morphisms `fa ⟶ b` of `ho Fun(K, D)` to morphisms `a ⟶ b ≫ g` of `ho Fun(K, C)` is bijective. -/
theorem AdjunctionUnitTransformation.IsUnit.bijective_natTransWhiskerRight
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) {K : SSet.{u}} (a : K ⟶ C)
    {fa : K ⟶ D} (ha : a ≫ f = fa) (b : K ⟶ D) (ηa : SSet.Homotopy a (fa ≫ g))
    (hηa : ηa.h = a ▷ (Δ[1] : SSet.{u}) ≫ η.h) :
    Function.Bijective fun φ : functorHomotopyObj fa ⟶ functorHomotopyObj b ↦
      natTransHom ηa ≫ natTransWhiskerRight g rfl rfl φ := by
  obtain ⟨adj, hadj⟩ := η.exists_adjunction_postcompose hη K
  let w := SSet.functionSpaceVertexEquiv K C a
  let F := mapHomotopyCategory ((ihom K).map f)
  let G := mapHomotopyCategory ((ihom K).map g)
  have hF : F.obj (HomotopyCategory.mk w) = functorHomotopyObj fa :=
    (functorHomotopyObj_post a f).trans (congrArg functorHomotopyObj ha)
  have hGF : G.obj (F.obj (HomotopyCategory.mk w)) = functorHomotopyObj (fa ≫ g) :=
    (congrArg G.obj hF).trans (functorHomotopyObj_post fa g)
  -- The unit of the adjunction at `a` is the class of `ηa`.
  have hu : adj.unit.app (HomotopyCategory.mk w) ≫ eqToHom hGF = natTransHom ηa := by
    rw [hadj w]
    refine Eq.trans ?_ (eqToHom_homMk_eqToHom ((η.postcompose K).component w)
      (natTransEdge ηa) ?_ rfl hGF)
    · exact (Category.id_comp _).symm
    · refine (postcompose_component_edge η a).trans ?_
      change _ = SSet.yonedaEquiv (curry ηa.h)
      rw [hηa]
  have key (φ : functorHomotopyObj fa ⟶ functorHomotopyObj b) :
      natTransHom ηa ≫ natTransWhiskerRight g rfl rfl φ =
        adj.homEquiv _ _ (eqToHom hF ≫ φ) ≫ eqToHom (functorHomotopyObj_post b g) := by
    rw [Adjunction.homEquiv_unit, ← hu, Functor.map_comp, eqToHom_map]
    simp only [natTransWhiskerRight, Category.assoc, eqToHom_trans_assoc]
  let e : (functorHomotopyObj fa ⟶ functorHomotopyObj b) ≃
      (functorHomotopyObj a ⟶ functorHomotopyObj (b ≫ g)) :=
    ((Iso.homCongr (eqToIso hF).symm (Iso.refl _)).trans (adj.homEquiv _ _)).trans
      (Iso.homCongr (Iso.refl _) (eqToIso (functorHomotopyObj_post b g)))
  have he (φ : functorHomotopyObj fa ⟶ functorHomotopyObj b) :
      natTransHom ηa ≫ natTransWhiskerRight g rfl rfl φ = e φ := by
    rw [key]
    change _ = 𝟙 _ ≫ (adj.homEquiv _ _) ((eqToIso hF).symm.inv ≫ φ ≫ (Iso.refl _).hom) ≫
      (eqToIso (functorHomotopyObj_post b g)).hom
    simp only [Iso.symm_inv, eqToIso.hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  convert e.bijective using 1
  funext φ
  exact he φ

/-- **The canonical comparison of left adjoints.** Let `η` be the unit of an adjunction between
`f` and `g`, and let `η'` be a transformation from the identity to `f' ≫ g`. There is a unique
morphism `φ : f ⟶ f'` of `ho Fun(C, D)` such that `η ≫ g ∘ φ = η'` in `ho Fun(C, C)`. -/
theorem AdjunctionUnitTransformation.IsUnit.existsUnique_comparison
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) {f' : C ⟶ D}
    (η' : AdjunctionUnitTransformation f' g) :
    ∃! φ : functorHomotopyObj f ⟶ functorHomotopyObj f',
      natTransHom η ≫ natTransWhiskerRight g rfl rfl φ = natTransHom η' := by
  have h := hη.bijective_natTransWhiskerRight (𝟙 C) (Category.id_comp f) f' η (by simp)
  obtain ⟨φ, hφ⟩ := h.2 (natTransHom η')
  exact ⟨φ, hφ, fun ψ hψ ↦ h.1 (hψ.trans hφ.symm)⟩

/-- **Comparisons of units are isomorphisms.** If `η` and `η'` are units for `f` and `f'` with the
same right adjoint `g`, the canonical comparison `φ : f ⟶ f'` is an isomorphism of
`ho Fun(C, D)`. -/
theorem AdjunctionUnitTransformation.IsUnit.isIso_comparison
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) {f' : C ⟶ D}
    {η' : AdjunctionUnitTransformation f' g} (hη' : η'.IsUnit)
    {φ : functorHomotopyObj f ⟶ functorHomotopyObj f'}
    (hφ : natTransHom η ≫ natTransWhiskerRight g rfl rfl φ = natTransHom η') : IsIso φ := by
  obtain ⟨ψ, hψ, -⟩ := hη'.existsUnique_comparison η
  obtain ⟨φ₀, -, hu⟩ := hη.existsUnique_comparison η
  obtain ⟨φ₁, -, hu'⟩ := hη'.existsUnique_comparison η'
  refine ⟨ψ, ?_, ?_⟩
  · refine (hu _ ?_).trans (hu _ ?_).symm
    · beta_reduce
      rw [natTransWhiskerRight_comp g rfl rfl rfl, reassoc_of% hφ, hψ]
    · beta_reduce
      rw [natTransWhiskerRight_id, Category.comp_id]
  · refine (hu' _ ?_).trans (hu' _ ?_).symm
    · beta_reduce
      rw [natTransWhiskerRight_comp g rfl rfl rfl, reassoc_of% hψ, hφ]
    · beta_reduce
      rw [natTransWhiskerRight_id, Category.comp_id]

/-- The canonical comparison of two left adjoints is represented by a natural transformation
`α` from `f` to `f'` whose components are equivalences. At every object `x`, the unit `η'_x` is
the composite of `η_x` and `g(α_x)` in the homotopy category of `C`. -/
theorem AdjunctionUnitTransformation.IsUnit.exists_comparison_homotopy
    {η : AdjunctionUnitTransformation f g} (hη : η.IsUnit) {f' : C ⟶ D}
    {η' : AdjunctionUnitTransformation f' g} (hη' : η'.IsUnit) :
    ∃ α : SSet.Homotopy f f',
      natTransHom η ≫ natTransHom (SliceClassification.homotopyPostcomp g α) = natTransHom η' ∧
      IsIso (natTransHom α) ∧
      (∀ x : C _⦋0⦌, IsIso (homMk (SliceClassification.homEdge α x))) ∧
      ∀ x : C _⦋0⦌, homMk (η.component x) ≫ homMk ((SliceClassification.homEdge α x).map g) =
        homMk (η'.component x) := by
  obtain ⟨φ, hφ, -⟩ := hη.existsUnique_comparison η'
  obtain ⟨α, rfl⟩ := exists_natTransHom_eq φ
  have hw : natTransWhiskerRight g rfl rfl (natTransHom α) =
      natTransHom (SliceClassification.homotopyPostcomp g α) :=
    natTransWhiskerRight_natTransHom g rfl rfl α _ rfl
  rw [hw] at hφ
  have hi : IsIso (natTransHom α) := hη.isIso_comparison hη' (hw ▸ hφ)
  refine ⟨α, hφ, hi, fun x ↦ ?_, fun x ↦ ?_⟩
  · have := functorSimplicialSet_quasicategory C D
    have h := (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
      (natTransEdge α)).1 hi x
    have he : ((natTransEdge α).map
        (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation C D x)).edge =
          (SliceClassification.homEdge α x).edge := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, SliceClassification.homEdge_yoneda]
      change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (curry α.h)) ≫ evalAtVertex x D = _
      rw [Equiv.symm_apply_apply, comp_evalAtVertex, uncurry_curry]
    exact isIso_homMk_of_edge_eq _ _ he h
  · have h := homMk_homEdge_comp_of_natTransHom_comp hφ x
    rwa [SliceClassification.homEdge_homotopyPostcomp] at h

/-- **Composite units in the homotopy category of functors.** Let `η` and `η'` be units for
`f ⊣ g` and `f' ⊣ g'`. There is a unit `θ` for `f ≫ f'` and `g' ≫ g` whose class in
`ho Fun(C, C)` is the composite of the classes of `η` and of the whiskered transformation
`g ∘ η' ∘ f`. -/
theorem AdjunctionUnitTransformation.IsUnit.exists_natTransHom_comp {E : SSet.{u}}
    [E.Quasicategory] {f' : D ⟶ E} {g' : E ⟶ D} {η : AdjunctionUnitTransformation f g}
    {η' : AdjunctionUnitTransformation f' g'} (hη : η.IsUnit) (hη' : η'.IsUnit) :
    ∃ θ : AdjunctionUnitTransformation (f ≫ f') (g' ≫ g), θ.IsUnit ∧
      natTransHom η ≫ natTransHom (η'.whiskered f g) = natTransHom θ := by
  obtain ⟨θ, hθ⟩ := exists_natTransHom_eq (natTransHom η ≫ natTransHom (η'.whiskered f g))
  refine ⟨θ, hη.comp hη' θ fun x ↦ ?_, hθ.symm⟩
  have h := homMk_homEdge_comp_of_natTransHom_comp hθ.symm x
  refine Eq.trans ?_ h
  exact congrArg (homMk (η.component x) ≫ ·)
    (congrArg homMk (Edge.ext (η'.whiskered_component f g x))).symm

omit [C.Quasicategory] [D.Quasicategory] in
/-- **Restricted units in the homotopy category of functors.** Let `θ` be the restriction of a
transformation `η` to full subcategories `V` and `W`. Then the class of `θ`, whiskered by the
inclusion of `V`, is the class of `η` restricted along the inclusion. -/
theorem AdjunctionUnitTransformation.natTransWhiskerRight_restrict_fullSubcategories
    (η : AdjunctionUnitTransformation f g)
    {V : ObjectProperty C.HomotopyCategory} {W : ObjectProperty D.HomotopyCategory}
    {f' : (fullSubcategory C V : SSet.{u}) ⟶ (fullSubcategory D W : SSet.{u})}
    {g' : (fullSubcategory D W : SSet.{u}) ⟶ (fullSubcategory C V : SSet.{u})}
    (hf : f' ≫ (fullSubcategory D W).ι = (fullSubcategory C V).ι ≫ f)
    (hg : g' ≫ (fullSubcategory C V).ι = (fullSubcategory D W).ι ≫ g)
    (θ : AdjunctionUnitTransformation f' g')
    (hθ : θ.h ≫ (fullSubcategory C V).ι = (fullSubcategory C V).ι ▷ Δ[1] ≫ η.h) :
    natTransWhiskerRight (fullSubcategory C V).ι (by simp)
        (by rw [Category.assoc, hg, reassoc_of% hf]) (natTransHom θ) =
      natTransWhiskerLeft (fullSubcategory C V).ι rfl rfl (natTransHom η) :=
  natTransWhiskerRight_eq_natTransWhiskerLeft _ θ η hθ _ _

end Units

end

end HigherToposTheory
