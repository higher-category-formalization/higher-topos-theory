module

public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
public import HigherToposTheory.Chapter6.SemiSimplexCoskeletal
import HigherToposTheory.Chapter4.CofinalComposition

/-!
# The semisimplex category and semisimplicial objects

[HTT Notation 6.5.3.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=694)
(April 9, 2017, printed p. 676). The semisimplex category `Δ_s` (`SemiSimplexCategory`)
is the wide subcategory of `Δ` (`SimplexCategory`) with the same objects and injective
order-preserving maps as morphisms. A semisimplicial object of an `∞`-category `C` is a
diagram `N(Δ_s)ᵒᵖ ⟶ C`.

This module exposes the subcategory characterization of `SemiSimplexCategory ⥤ SimplexCategory`,
defines the universe-polymorphic opposite nerve `(semiSimplexCategoryNerve.{u}).op`,
`SemisimplicialObjectIn`, and `semisimplicialObjectCategory`, constructs the functorial
restriction from simplicial objects to semisimplicial objects, proves its comparison with
ordinary semisimplicial objects in `nerve D`, and connects directly to HTT Lemma 6.5.3.7
(`SemiSimplexCofinality`) and HTT Lemma 6.5.3.8 (`SemiSimplexCoskeletal`).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ## Subcategory characterization of `Δ_s ↪ Δ` -/

/-- The inclusion `SemiSimplexCategory.toSimplexCategory : Δ_s ⥤ Δ` is bijective on objects. -/
theorem semiSimplexToSimplex_obj_bijective :
    Function.Bijective SemiSimplexCategory.toSimplexCategory.obj := by
  constructor
  · intro a b h
    cases a; cases b
    exact congrArg SemiSimplexCategory.mk (congrArg SimplexCategory.len h)
  · intro n
    exact ⟨⦋n.len⦌ₛ, rfl⟩

/-- The inclusion `SemiSimplexCategory.toSimplexCategory : Δ_s ⥤ Δ` is injective on morphisms. -/
theorem semiSimplexToSimplex_map_injective {n m : SemiSimplexCategory} :
    Function.Injective (SemiSimplexCategory.toSimplexCategory.map (X := n) (Y := m)) :=
  SemiSimplexCategory.toSimplexCategory.map_injective

/-- Every morphism `⦋n⦌ₛ ⟶ ⦋m⦌ₛ` in `Δ_s` satisfies `n ≤ m`. -/
theorem le_of_semiSimplexHom {n m : SemiSimplexCategory} (f : n ⟶ m) :
    n.len ≤ m.len := by
  have h := Fintype.card_le_of_injective _ (SemiSimplexCategory.homEquiv f).injective
  simpa only [Fintype.card_fin, Nat.add_le_add_iff_right] using h

/-- Morphisms `n ⟶ m` in `Δ_s` identify with strictly monotone maps
`Fin (n.len + 1) → Fin (m.len + 1)`. -/
@[expose]
def semiSimplexHomEquivStrictMono (n m : SemiSimplexCategory) :
    (n ⟶ m) ≃ { f : Fin (n.len + 1) → Fin (m.len + 1) // StrictMono f } where
  toFun f := ⟨SemiSimplexCategory.homEquiv f, (SemiSimplexCategory.homEquiv f).strictMono⟩
  invFun f := SemiSimplexCategory.homEquiv.symm (OrderEmbedding.ofStrictMono f.1 f.2)
  left_inv f := by
    apply SemiSimplexCategory.hom_ext
    ext i
    rfl
  right_inv f := by
    ext i
    rfl

@[simp]
theorem semiSimplexHomEquivStrictMono_apply {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (semiSimplexHomEquivStrictMono n m f).1 = SemiSimplexCategory.homEquiv f :=
  rfl

@[simp]
theorem semiSimplexHomEquivStrictMono_symm_apply {n m : SemiSimplexCategory}
    (f : { g : Fin (n.len + 1) → Fin (m.len + 1) // StrictMono g }) (i : Fin (n.len + 1)) :
    SemiSimplexCategory.homEquiv ((semiSimplexHomEquivStrictMono n m).symm f) i = f.1 i :=
  rfl

/-- Morphisms `n ⟶ m` in `Δ_s` identify with injective order-preserving maps in `Δ`. -/
@[expose]
def semiSimplexHomEquivInjective (n m : SemiSimplexCategory) :
    (n ⟶ m) ≃
      { f : SemiSimplexCategory.toSimplexCategory.obj n ⟶
          SemiSimplexCategory.toSimplexCategory.obj m // Function.Injective f.toOrderHom } where
  toFun f := ⟨SemiSimplexCategory.toSimplexCategory.map f,
    (SemiSimplexCategory.homEquiv f).injective⟩
  invFun f :=
    @SemiSimplexCategory.homOfMono n m f.1 (SimplexCategory.mono_iff_injective.2 f.2)
  left_inv f := by
    apply SemiSimplexCategory.toSimplexCategory.map_injective
    exact @SemiSimplexCategory.toSimplexCategory_map_homOfMono n m
      (SemiSimplexCategory.toSimplexCategory.map f)
      (SimplexCategory.mono_iff_injective.2 (SemiSimplexCategory.homEquiv f).injective)
  right_inv f := by
    apply Subtype.ext
    exact @SemiSimplexCategory.toSimplexCategory_map_homOfMono n m f.1
      (SimplexCategory.mono_iff_injective.2 f.2)

@[simp]
theorem semiSimplexHomEquivInjective_apply {n m : SemiSimplexCategory} (f : n ⟶ m) :
    (semiSimplexHomEquivInjective n m f).1 = SemiSimplexCategory.toSimplexCategory.map f :=
  rfl

/-- A morphism in `Δ` lies in the image of `Δ_s ⥤ Δ` if and only if its underlying order map
is injective. -/
theorem mem_range_toSimplexCategory_map_iff {n m : SemiSimplexCategory}
    (f : SemiSimplexCategory.toSimplexCategory.obj n ⟶
      SemiSimplexCategory.toSimplexCategory.obj m) :
    f ∈ Set.range (SemiSimplexCategory.toSimplexCategory.map (X := n) (Y := m)) ↔
      Function.Injective f.toOrderHom := by
  constructor
  · rintro ⟨g, rfl⟩
    exact (SemiSimplexCategory.homEquiv g).injective
  · intro hf
    refine ⟨(semiSimplexHomEquivInjective n m).symm ⟨f, hf⟩, ?_⟩
    exact @SemiSimplexCategory.toSimplexCategory_map_homOfMono n m f
      (SimplexCategory.mono_iff_injective.2 hf)

/-- A morphism in `Δ` lies in the image of `Δ_s ⥤ Δ` if and only if its underlying map is
strictly monotone. -/
theorem mem_range_toSimplexCategory_map_iff_strictMono {n m : SemiSimplexCategory}
    (f : SemiSimplexCategory.toSimplexCategory.obj n ⟶
      SemiSimplexCategory.toSimplexCategory.obj m) :
    f ∈ Set.range (SemiSimplexCategory.toSimplexCategory.map (X := n) (Y := m)) ↔
      StrictMono f.toOrderHom := by
  rw [mem_range_toSimplexCategory_map_iff]
  exact ⟨fun h => f.toOrderHom.monotone.strictMono_of_injective h, StrictMono.injective⟩

/-- A morphism in `Δ` lies in the image of `Δ_s ⥤ Δ` if and only if it is a monomorphism in `Δ`. -/
theorem mem_range_toSimplexCategory_map_iff_mono {n m : SemiSimplexCategory}
    (f : SemiSimplexCategory.toSimplexCategory.obj n ⟶
      SemiSimplexCategory.toSimplexCategory.obj m) :
    f ∈ Set.range (SemiSimplexCategory.toSimplexCategory.map (X := n) (Y := m)) ↔ Mono f := by
  rw [mem_range_toSimplexCategory_map_iff, SimplexCategory.mono_iff_injective]

/-- The `i`-th coface morphism `⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ` in `Δ_s`. -/
@[expose]
def semiSimplexδ {n : ℕ} (i : Fin (n + 2)) : ⦋n⦌ₛ ⟶ ⦋n + 1⦌ₛ :=
  @SemiSimplexCategory.homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
    (inferInstanceAs (Mono (SimplexCategory.δ i)))

@[simp]
theorem toSimplexCategory_map_semiSimplexδ {n : ℕ} (i : Fin (n + 2)) :
    SemiSimplexCategory.toSimplexCategory.map (semiSimplexδ i) = SimplexCategory.δ i :=
  @SemiSimplexCategory.toSimplexCategory_map_homOfMono ⦋n⦌ₛ ⦋n + 1⦌ₛ (SimplexCategory.δ i)
    (inferInstanceAs (Mono (SimplexCategory.δ i)))

/-- No codegeneracy map `SimplexCategory.σ i : ⦋n + 1⦌ ⟶ ⦋n⦌` belongs to `Δ_s`. -/
theorem not_mem_range_toSimplexCategory_map_σ {n : ℕ} (i : Fin (n + 1)) :
    SimplexCategory.σ i ∉
      Set.range (SemiSimplexCategory.toSimplexCategory.map (X := ⦋n + 1⦌ₛ) (Y := ⦋n⦌ₛ)) := by
  rintro ⟨g, _⟩
  have h := le_of_semiSimplexHom g
  exact Nat.not_succ_le_self n h

/-! ## The opposite nerve `N(Δ_s)ᵒᵖ` and its inclusion into `N(Δ)ᵒᵖ` -/

/-- A universe-`u` nerve of the semisimplex category `Δ_s`, obtained by raising objects and arrows
with Mathlib's `AsSmall`, matching `simplexCategoryNerve`. -/
@[expose]
def semiSimplexCategoryNerve : SSet.{u} :=
  nerve (AsSmall.{u} SemiSimplexCategory)

/-- In universe `0`, `semiSimplexCategoryNerve.{0}` is canonically isomorphic to
`nerve SemiSimplexCategory`. -/
@[expose]
def semiSimplexCategoryNerveZeroIso :
    semiSimplexCategoryNerve.{0} ≅ nerve SemiSimplexCategory where
  hom := nerveMap (AsSmall.down (C := SemiSimplexCategory))
  inv := nerveMap (AsSmall.up (C := SemiSimplexCategory))
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The nerve of the inclusion functor `Δ_s ↪ Δ` in universe `u`. -/
@[expose]
def semiSimplexCategoryNerveInclusion :
    semiSimplexCategoryNerve.{u} ⟶ simplexCategoryNerve.{u} :=
  nerveMap (AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory ⋙ AsSmall.up)

private theorem asSmall_semiSimplex_obj_injective :
    Function.Injective
      (AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory ⋙ AsSmall.up :
        AsSmall.{u} SemiSimplexCategory ⥤ AsSmall.{u} SimplexCategory).obj := by
  intro a b h
  rcases a with ⟨⟨na⟩⟩
  rcases b with ⟨⟨nb⟩⟩
  have hlen : na = nb :=
    congrArg (fun z : AsSmall.{u} SimplexCategory => (AsSmall.down.obj z).len) h
  subst hlen
  rfl

instance : Mono semiSimplexCategoryNerveInclusion.{u} := by
  have : ∀ n, Mono (semiSimplexCategoryNerveInclusion.{u}.app n) := by
    intro n
    rw [mono_iff_injective]
    intro x y h
    let F : AsSmall.{u} SemiSimplexCategory ⥤ AsSmall.{u} SimplexCategory :=
      AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory ⋙ AsSmall.up
    have hobj : ∀ i, x.obj i = y.obj i := fun i =>
      asSmall_semiSimplex_obj_injective.{u} (congrArg (fun z => z.obj i) h)
    refine CategoryTheory.Functor.ext hobj ?_
    intro i j f
    have hmap := CategoryTheory.Functor.congr_hom h f
    have hmap' : F.map (x.map f) =
        eqToHom (congrArg F.obj (hobj i)) ≫ F.map (y.map f) ≫
          eqToHom (congrArg F.obj (hobj j)).symm := hmap
    have hF : F.map (x.map f) =
        F.map (eqToHom (hobj i) ≫ y.map f ≫ eqToHom (hobj j).symm) := by
      simpa only [Functor.map_comp, eqToHom_map] using hmap'
    exact ULift.ext (SemiSimplexCategory.toSimplexCategory.map_injective (congrArg ULift.down hF))
  exact NatTrans.mono_of_mono_app _

/-- The opposite nerve inclusion `N(Δ_s)ᵒᵖ ↪ N(Δ)ᵒᵖ` in universe `u`. -/
@[expose]
def semiSimplexNerveOpInclusion :
    (semiSimplexCategoryNerve.{u}).op ⟶ (simplexCategoryNerve.{u}).op :=
  opFunctor.map semiSimplexCategoryNerveInclusion.{u}

instance : Mono semiSimplexNerveOpInclusion.{u} := by
  have : ∀ n, Mono (semiSimplexNerveOpInclusion.{u}.app n) := by
    intro n
    rw [mono_iff_injective]
    intro x y h
    exact (mono_iff_injective (semiSimplexCategoryNerveInclusion.{u}.app n)).1 inferInstance h
  exact NatTrans.mono_of_mono_app _

/-- Canonical isomorphism `N((AsSmall Δ_s)ᵒᵖ) ≅ N(AsSmall Δ_s)ᵒᵖ`. -/
@[expose]
def semiSimplexNerveOpIso :
    SemiSimplexCoskeletal.SemiSimplexIndex.{u} ≅ (semiSimplexCategoryNerve.{u}).op :=
  nerveOpIso (AsSmall.{u} SemiSimplexCategory)

/-- Canonical isomorphism `N((AsSmall Δ)ᵒᵖ) ≅ N(AsSmall Δ)ᵒᵖ`. -/
@[expose]
def simplexNerveOpIso :
    SemiSimplexCoskeletal.SimplexIndex.{u} ≅ (simplexCategoryNerve.{u}).op :=
  nerveOpIso (AsSmall.{u} SimplexCategory)

/-- Under the canonical isomorphism `nerve Cᵒᵖ ≅ (nerve C).op`, `semiSimplexNerveOpInclusion`
agrees with `SemiSimplexCoskeletal.semiSimplexInclusion` (HTT 6.5.3.8). -/
@[reassoc]
theorem semiSimplexInclusion_comp_simplexNerveOpIso_hom :
    SemiSimplexCoskeletal.semiSimplexInclusion.{u} ≫ simplexNerveOpIso.{u}.hom =
      semiSimplexNerveOpIso.{u}.hom ≫ semiSimplexNerveOpInclusion.{u} :=
  nerveMap_op_comp_nerveOpIso_hom
    (SemiSimplexCoskeletal.raisedFunctor.{u} SemiSimplexCategory.toSimplexCategory)

private def asSmallOpIso (C : Type) [SmallCategory C] :
    Cat.of (AsSmall.{u} Cᵒᵖ) ≅ Cat.of (AsSmall.{u} C)ᵒᵖ where
  hom :=
    ({ obj := fun x => op (AsSmall.up.obj (AsSmall.down.obj x).unop)
       map := fun f => (AsSmall.up.map (AsSmall.down.map f).unop).op } :
      AsSmall.{u} Cᵒᵖ ⥤ (AsSmall.{u} C)ᵒᵖ).toCatHom
  inv :=
    ({ obj := fun x => AsSmall.up.obj (op (AsSmall.down.obj x.unop))
       map := fun f => AsSmall.up.map (AsSmall.down.map f.unop).op } :
      (AsSmall.{u} C)ᵒᵖ ⥤ AsSmall.{u} Cᵒᵖ).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- HTT Lemma 6.5.3.7 in the `SemiSimplexCoskeletal.semiSimplexInclusion` presentation:
the inclusion `N((AsSmall Δ_s)ᵒᵖ) ⟶ N((AsSmall Δ)ᵒᵖ)` is cofinal. -/
theorem isCofinal_semiSimplexInclusion :
    IsCofinal SemiSimplexCoskeletal.semiSimplexInclusion.{u} := by
  have hSq :
      nerveMap (AsSmall.down ⋙ SemiSimplexCategory.toSimplexCategory.op ⋙ AsSmall.up :
          AsSmall.{u} SemiSimplexCategoryᵒᵖ ⥤ AsSmall.{u} SimplexCategoryᵒᵖ) ≫
        (nerveFunctor.mapIso (asSmallOpIso.{u} SimplexCategory)).hom =
      (nerveFunctor.mapIso (asSmallOpIso.{u} SemiSimplexCategory)).hom ≫
        SemiSimplexCoskeletal.semiSimplexInclusion.{u} :=
    rfl
  have hL : IsCofinal ((nerveFunctor.mapIso (asSmallOpIso.{u} SemiSimplexCategory)).hom ≫
      SemiSimplexCoskeletal.semiSimplexInclusion.{u}) := by
    rw [← hSq]
    exact IsCofinal.comp isCofinal_nerveMap_asSmall_op_toSimplexCategory
      (isCofinal_of_isIso (nerveFunctor.mapIso (asSmallOpIso.{u} SimplexCategory)).hom)
  exact (isCofinal_comp_iff
    (isCofinal_of_isIso (nerveFunctor.mapIso (asSmallOpIso.{u} SemiSimplexCategory)).hom) _).1 hL

/-- HTT Lemma 6.5.3.7 on the opposite-nerve presentation `N(Δ_s)ᵒᵖ ↪ N(Δ)ᵒᵖ`:
`semiSimplexNerveOpInclusion` is cofinal. -/
theorem isCofinal_semiSimplexNerveOpInclusion :
    IsCofinal semiSimplexNerveOpInclusion.{u} := by
  have hL : IsCofinal (semiSimplexNerveOpIso.{u}.hom ≫ semiSimplexNerveOpInclusion.{u}) := by
    rw [← semiSimplexInclusion_comp_simplexNerveOpIso_hom]
    exact IsCofinal.comp isCofinal_semiSimplexInclusion
      (isCofinal_of_isIso simplexNerveOpIso.{u}.hom)
  exact (isCofinal_comp_iff (isCofinal_of_isIso semiSimplexNerveOpIso.{u}.hom) _).1 hL

/-! ## Semisimplicial objects in an `∞`-category (HTT Notation 6.5.3.6) -/

/-- **HTT Notation 6.5.3.6.** A semisimplicial object of an `∞`-category `C` is a diagram
`N(Δ_s)ᵒᵖ ⟶ C`. -/
abbrev SemisimplicialObjectIn (C : SSet.{u}) := (semiSimplexCategoryNerve.{u}).op ⟶ C

/-- The functor `∞`-category `Fun(N(Δ_s)ᵒᵖ, C)` of semisimplicial objects in `C`,
paralleling `simplicialObjectCategory`. -/
abbrev semisimplicialObjectCategory (C : SSet.{u}) : SSet.{u} :=
  (ihom (semiSimplexCategoryNerve.{u}).op).obj C

/-- Evaluation of a semisimplicial object at degree `n`, corresponding to `[n]` in `N(Δ_s)ᵒᵖ`. -/
@[expose]
def SemisimplicialObjectIn.degree {C : SSet.{u}} (U : SemisimplicialObjectIn C) (n : ℕ) :
    (Δ[0] : SSet.{u}) ⟶ C :=
  SSet.const (nerveVertex (op (AsSmall.up.obj ⦋n⦌ₛ) : (AsSmall.{u} SemiSimplexCategory)ᵒᵖ)) ≫
    semiSimplexNerveOpIso.{u}.hom ≫ U

/-- Degree evaluation commutes with postcomposition by any map `F : C ⟶ D`. -/
theorem SemisimplicialObjectIn.degree_comp {C D : SSet.{u}}
    (U : SemisimplicialObjectIn C) (F : C ⟶ D) (n : ℕ) :
    SemisimplicialObjectIn.degree (U ≫ F) n = U.degree n ≫ F := by
  simp only [SemisimplicialObjectIn.degree, Category.assoc]

/-- The degree-`n` term of `U` is the value of `U` at the vertex `[n]` of `N(Δ_s)ᵒᵖ`. -/
theorem SemisimplicialObjectIn.yonedaEquiv_degree {C : SSet.{u}}
    (U : SemisimplicialObjectIn C) (n : ℕ) :
    SSet.yonedaEquiv (U.degree n) =
      U.app (op ⦋0⦌) (SSet.opObjEquiv.symm (nerveVertex (AsSmall.up.obj ⦋n⦌ₛ))) := by
  rw [SemisimplicialObjectIn.degree, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  refine congrArg (U.app (op ⦋0⦌)) ?_
  apply SSet.opObjEquiv.injective
  apply ComposableArrows.ext₀
  exact nerveOpIso_hom_app_obj _ _ 0

/-- The `i`-th face edge `U_{n+1} ⟶ U_n` of a semisimplicial object `U`. -/
@[expose]
def SemisimplicialObjectIn.face {C : SSet.{u}} (U : SemisimplicialObjectIn C) {n : ℕ}
    (i : Fin (n + 2)) : (Δ[1] : SSet.{u}) ⟶ C :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ ((AsSmall.up (C := SemiSimplexCategory)).map (semiSimplexδ i)).op :
      SemiSimplexCoskeletal.SemiSimplexIndex.{u} _⦋1⦌) ≫
    semiSimplexNerveOpIso.{u}.hom ≫ U

/-- Face evaluation commutes with postcomposition by any map `F : C ⟶ D`. -/
theorem SemisimplicialObjectIn.face_comp {C D : SSet.{u}}
    (U : SemisimplicialObjectIn C) (F : C ⟶ D) {n : ℕ} (i : Fin (n + 2)) :
    SemisimplicialObjectIn.face (U ≫ F) i = U.face i ≫ F := by
  simp only [SemisimplicialObjectIn.face, Category.assoc]

/-- The source of the `i`-th face edge `U.face i` is `U.degree (n + 1)`. -/
theorem SemisimplicialObjectIn.face_source {C : SSet.{u}} (U : SemisimplicialObjectIn C)
    {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ U.face i = U.degree (n + 1) := by
  dsimp only [SemisimplicialObjectIn.face, SemisimplicialObjectIn.degree]
  rw [← Category.assoc]
  congr 1
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (X := SemiSimplexCoskeletal.SemiSimplexIndex.{u})
    (n := 0) (ComposableArrows.mk₁ ((AsSmall.up (C := SemiSimplexCategory)).map (semiSimplexδ i)).op)
    (1 : Fin 2)
  refine h.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  apply ComposableArrows.ext₀
  rfl

/-- The target of the `i`-th face edge `U.face i` is `U.degree n`. -/
theorem SemisimplicialObjectIn.face_target {C : SSet.{u}} (U : SemisimplicialObjectIn C)
    {n : ℕ} (i : Fin (n + 2)) :
    stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ U.face i = U.degree n := by
  dsimp only [SemisimplicialObjectIn.face, SemisimplicialObjectIn.degree]
  rw [← Category.assoc]
  congr 1
  have h := stdSimplex.δ_comp_yonedaEquiv_symm (X := SemiSimplexCoskeletal.SemiSimplexIndex.{u})
    (n := 0) (ComposableArrows.mk₁ ((AsSmall.up (C := SemiSimplexCategory)).map (semiSimplexδ i)).op)
    (0 : Fin 2)
  refine h.trans ?_
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_const]
  apply ComposableArrows.ext₀
  rfl

/-! ## Functorial restriction from simplicial objects to semisimplicial objects -/

/-- Restrict a simplicial object `U : N(Δ)ᵒᵖ ⟶ C` to its underlying semisimplicial object
`U|_{N(Δ_s)ᵒᵖ} : N(Δ_s)ᵒᵖ ⟶ C`. -/
@[expose]
def SimplicialObjectIn.toSemisimplicial {C : SSet.{u}} (U : SimplicialObjectIn C) :
    SemisimplicialObjectIn C :=
  semiSimplexNerveOpInclusion.{u} ≫ U

/-- Explicit formula for restricting a simplicial object to a semisimplicial object. -/
theorem SimplicialObjectIn.toSemisimplicial_eq {C : SSet.{u}} (U : SimplicialObjectIn C) :
    U.toSemisimplicial = semiSimplexNerveOpInclusion.{u} ≫ U :=
  rfl

/-- Restriction to semisimplicial objects commutes with postcomposition by any functor `C ⟶ D`. -/
theorem SimplicialObjectIn.toSemisimplicial_comp {C D : SSet.{u}}
    (U : SimplicialObjectIn C) (F : C ⟶ D) :
    SimplicialObjectIn.toSemisimplicial (U ≫ F) = U.toSemisimplicial ≫ F := by
  simp only [SimplicialObjectIn.toSemisimplicial, Category.assoc]

/-- Restriction to a semisimplicial object preserves every degree-`n` vertex. -/
theorem SimplicialObjectIn.toSemisimplicial_degree {C : SSet.{u}}
    (U : SimplicialObjectIn C) (n : ℕ) :
    U.toSemisimplicial.degree n = U.degree n := by
  apply SSet.yonedaEquiv.injective
  rw [SemisimplicialObjectIn.yonedaEquiv_degree, SimplicialObjectIn.yonedaEquiv_degree]
  rfl

/-- The functorial restriction map `Fun(N(Δ)ᵒᵖ, C) ⟶ Fun(N(Δ_s)ᵒᵖ, C)` from simplicial objects
to semisimplicial objects, natural in `C`. -/
@[expose]
def simplicialToSemisimplicialRestriction :
    ihom (simplexCategoryNerve.{u}).op ⟶ ihom (semiSimplexCategoryNerve.{u}).op :=
  MonoidalClosed.pre semiSimplexNerveOpInclusion.{u}

/-- Naturality of restriction with respect to postcomposition `F : C ⟶ D`. -/
@[reassoc]
theorem simplicialToSemisimplicialRestriction_natural {C D : SSet.{u}} (F : C ⟶ D) :
    (ihom (simplexCategoryNerve.{u}).op).map F ≫ simplicialToSemisimplicialRestriction.app D =
      simplicialToSemisimplicialRestriction.app C ≫ (ihom (semiSimplexCategoryNerve.{u}).op).map F :=
  simplicialToSemisimplicialRestriction.naturality F

/-- On vertices, `simplicialToSemisimplicialRestriction.app C` sends a simplicial object `U`
to `U.toSemisimplicial`. -/
theorem simplicialToSemisimplicialRestriction_vertex {C : SSet.{u}} (U : SimplicialObjectIn C) :
    (SSet.functionSpaceVertexEquiv (semiSimplexCategoryNerve.{u}).op C).symm
        ((simplicialToSemisimplicialRestriction.app C).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U)) =
      U.toSemisimplicial := by
  apply (SSet.functionSpaceVertexEquiv (semiSimplexCategoryNerve.{u}).op C).injective
  rw [Equiv.apply_symm_apply]
  have h1 :
      (simplicialToSemisimplicialRestriction.app C).app (op ⦋0⦌)
          (SSet.functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U) =
        SSet.yonedaEquiv (SSet.yonedaEquiv.symm
          (SSet.functionSpaceVertexEquiv (simplexCategoryNerve.{u}).op C U) ≫
            simplicialToSemisimplicialRestriction.app C) := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [h1]
  simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, MonoidalClosed.curryHomEquiv'_apply, MonoidalClosed.curry',
    simplicialToSemisimplicialRestriction, Equiv.symm_apply_apply]
  congr 1

/-! ## Agreement with HTT Lemmas 6.5.3.7 and 6.5.3.8 -/

/-- Consequence of HTT Lemma 6.5.3.7: for any quasicategory `C`, colimits of a simplicial object
identify with colimits of its underlying semisimplicial object. -/
theorem isColimitDiagram_toSemisimplicial_iff {C : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone (simplexCategoryNerve.{u}).op ⟶ C) :
    IsColimitDiagram q ↔
      IsColimitDiagram
        (simplicialJoinBifunctor.map
          (semiSimplexNerveOpInclusion.{u} ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ q) :=
  isColimitDiagram_restrict_iff isCofinal_semiSimplexNerveOpInclusion q

/-- Agreement with HTT Lemma 6.5.3.8 (`SemiSimplexCoskeletal`): a simplicial object `U` in a
quasicategory `C` is `n`-coskeletal if and only if its restriction `U.toSemisimplicial` is
`n`-semi-coskeletal. -/
theorem isCoskeletal_iff_isSemiCoskeletal_toSemisimplicial {C : SSet.{u}} [C.Quasicategory]
    (n : ℕ) (U : SimplicialObjectIn C) :
    SemiSimplexCoskeletal.IsCoskeletal n (simplexNerveOpIso.{u}.hom ≫ U) ↔
      SemiSimplexCoskeletal.IsSemiCoskeletal n
        (semiSimplexNerveOpIso.{u}.hom ≫ U.toSemisimplicial) := by
  have h := SemiSimplexCoskeletal.isCoskeletal_iff_isSemiCoskeletal n
    (simplexNerveOpIso.{u}.hom ≫ U)
  rwa [← Category.assoc, semiSimplexInclusion_comp_simplexNerveOpIso_hom, Category.assoc] at h

/-! ## Ordinary semisimplicial objects in `nerve D` -/

private abbrev RaisedSemiSimplexCategory := (AsSmall.{u} SemiSimplexCategory)ᵒᵖ

private def semisimplicialObjectRaise (D : Type u) [SmallCategory D] :
    (SemiSimplexCategoryᵒᵖ ⥤ D) ⥤ (RaisedSemiSimplexCategory.{u} ⥤ D) :=
  (Functor.whiskeringLeft _ _ _).obj (AsSmall.down (C := SemiSimplexCategory)).op

private def semisimplicialObjectLower (D : Type u) [SmallCategory D] :
    (RaisedSemiSimplexCategory.{u} ⥤ D) ⥤ (SemiSimplexCategoryᵒᵖ ⥤ D) :=
  (Functor.whiskeringLeft _ _ _).obj (AsSmall.up (C := SemiSimplexCategory)).op

private def semisimplicialObjectRaiseIso (D : Type u) [SmallCategory D] :
    Cat.of (SemiSimplexCategoryᵒᵖ ⥤ D) ≅ Cat.of (RaisedSemiSimplexCategory.{u} ⥤ D) where
  hom := (semisimplicialObjectRaise D).toCatHom
  inv := (semisimplicialObjectLower D).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

private def ihomPreIso {X Y Z : SSet.{u}} (e : X ≅ Y) :
    (ihom X).obj Z ≅ (ihom Y).obj Z where
  hom := (MonoidalClosed.pre e.inv).app Z
  inv := (MonoidalClosed.pre e.hom).app Z
  hom_inv_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.hom_inv_id,
      MonoidalClosed.pre_id, NatTrans.id_app]
  inv_hom_id := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, e.inv_hom_id,
      MonoidalClosed.pre_id, NatTrans.id_app]

/-- Analog of HTT Remark 6.1.2.3 for semisimplicial objects: the simplicial function object
`semisimplicialObjectCategory (nerve D)` is canonically isomorphic to the nerve of the ordinary
category `SemiSimplexCategoryᵒᵖ ⥤ D` of semisimplicial objects in `D`. -/
def ordinarySemisimplicialObjectNerveIso (D : Type u) [SmallCategory D] :
    nerve (SemiSimplexCategoryᵒᵖ ⥤ D) ≅ semisimplicialObjectCategory (nerve D) :=
  nerveFunctor.mapIso (semisimplicialObjectRaiseIso D) ≪≫
    nerveFunctorCategoryIso RaisedSemiSimplexCategory.{u} D ≪≫
    ihomPreIso semiSimplexNerveOpIso.{u}

/-- Every ordinary functor `F : SemiSimplexCategoryᵒᵖ ⥤ D` induces a semisimplicial object of
`nerve D`. -/
@[expose]
def semisimplicialObjectOfFunctor {D : Type u} [SmallCategory D]
    (F : SemiSimplexCategoryᵒᵖ ⥤ D) : SemisimplicialObjectIn (nerve D) :=
  semiSimplexNerveOpIso.{u}.inv ≫
    nerveMap ((AsSmall.down (C := SemiSimplexCategory)).op ⋙ F)

/-- Evaluation of `semisimplicialObjectOfFunctor F` at degree `n` is the constant vertex `F(⦋n⦌ₛ)`. -/
theorem semisimplicialObjectOfFunctor_degree {D : Type u} [SmallCategory D]
    (F : SemiSimplexCategoryᵒᵖ ⥤ D) (n : ℕ) :
    (semisimplicialObjectOfFunctor F).degree n = SSet.const (nerveVertex (F.obj (op ⦋n⦌ₛ))) := by
  dsimp only [SemisimplicialObjectIn.degree, semisimplicialObjectOfFunctor]
  rw [← Category.assoc semiSimplexNerveOpIso.{u}.hom, Iso.hom_inv_id, Category.id_comp]
  exact (SSet.const_comp _ _).trans (congrArg SSet.const (ComposableArrows.ext₀ rfl))

/-- Restricting the semisimplicial object induced by a simplicial object `G : SimplexCategoryᵒᵖ ⥤ D`
agrees with precomposing `G` by `SemiSimplexCategory.toSimplexCategory.op`. -/
theorem toSemisimplicial_of_ordinarySimplicialObject {D : Type u} [SmallCategory D]
    (G : SimplicialObject D) :
    SimplicialObjectIn.toSemisimplicial
        (simplexNerveOpIso.{u}.inv ≫
          nerveMap ((AsSmall.down (C := SimplexCategory)).op ⋙ G)) =
      semisimplicialObjectOfFunctor (SemiSimplexCategory.toSimplexCategory.op ⋙ G) := by
  dsimp only [SimplicialObjectIn.toSemisimplicial, semisimplicialObjectOfFunctor]
  have hInv : semiSimplexNerveOpInclusion.{u} ≫ simplexNerveOpIso.{u}.inv =
      semiSimplexNerveOpIso.{u}.inv ≫ SemiSimplexCoskeletal.semiSimplexInclusion.{u} := by
    rw [Iso.comp_inv_eq, Category.assoc, semiSimplexInclusion_comp_simplexNerveOpIso_hom,
      Iso.inv_hom_id_assoc]
  rw [← Category.assoc, hInv, Category.assoc]
  congr 1

end

end HigherToposTheory
