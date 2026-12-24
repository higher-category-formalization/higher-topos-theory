module

public import HigherToposTheory.Chapter1.StrictNerveSimplices
public import HigherToposTheory.Chapter5.SpacesEdgeTransport
import all HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter5.SpacesEdgeTransport

/-!
# Families of composable maps in the ∞-category of spaces

Let `A`, `B` and `X` be Kan complexes. Two composable maps `f : A ⟶ B` and `g : B ⟶ X` give a strict
triangle `spacesTriangleOfHom f g` in the ∞-category `spaces`. We put these triangles in families.

- `spacesMapFamily A X`: the family `Fun(A, X) × Δ[1] ⟶ spaces` whose value at a map `f` is the edge
  `f`.
- `spacesCompositionFamily A B X`: a family `(Fun(A, B) × Fun(B, X)) × Δ[2] ⟶ spaces` whose value at
  `(f, g)` is the triangle of `f` and `g`.
- `spacesPrecompFamily f X`: its restriction `Fun(B, X) × Δ[2] ⟶ spaces` to a fixed map `f`. Its
  sides are the constant family at `f` (`spacesPrecompFamily_first`), the family of all maps
  `g : B ⟶ X` (`spacesPrecompFamily_second`), and the family of the composites `f ≫ g`
  (`spacesPrecompFamily_long`).

The function complexes are lifted to the universe of `spaces`. Up to the comparison of `spaces` with
the nerve of a simplicial category, the families are the coherent composition prisms of
`HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles`.
-/

public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory MonoidalClosed
open Opposite
open HigherToposTheory.EnrichedCompositionTriangle (Label)
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

local notation "N" => simplicialNerveFunctor

/-- The maps of morphism spaces of an enriched functor are constant. -/
private def ConstHom {D : Type*} [EnrichedCategory SSet.{u} D] {C : Type*}
    [EnrichedCategory SSet.{u} C] (F : EnrichedFunctor SSet.{u} D C) : Prop :=
  ∀ (i j : D) (m) (p q : (i ⟶[SSet.{u}] j).obj m), (F.map i j).app m p = (F.map i j).app m q

private theorem ConstHom.comp {D C C' : Type*} [EnrichedCategory SSet.{u} D]
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} C'] {F : EnrichedFunctor SSet.{u} D C}
    (h : ConstHom F) (G : EnrichedFunctor SSet.{u} C C') : ConstHom (F.comp SSet.{u} G) :=
  fun i j m p q ↦ congrArg ((G.map _ _).app m) (h i j m p q)

private theorem ConstHom.precomp {D C C' : Type*} [EnrichedCategory SSet.{u} D]
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} C'] (F : EnrichedFunctor SSet.{u} D C)
    {G : EnrichedFunctor SSet.{u} C C'} (h : ConstHom G) : ConstHom (F.comp SSet.{u} G) :=
  fun _ _ m _ _ ↦ h _ _ m _ _

private theorem constHom_edge {C : SmallSimplicialCategory.{u}} (s : ((N).obj C) _⦋1⦌) :
    ConstHom (show EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) C from s) :=
  fun i j m p q ↦ congrArg _ ((subsingleton_hom_app i j m).elim p q)

/-- The enriched functor given by a map from a simplex to the nerve. -/
private abbrev simplexFunctor {C : SmallSimplicialCategory.{u}} {n : ℕ}
    (g : (Δ[n] : SSet.{u}) ⟶ (N).obj C) :
    EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) C :=
  SSet.yonedaEquiv g

private theorem constHom_of_edge {C : SmallSimplicialCategory.{u}} {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌)
    (e : (Δ[1] : SSet.{u}) ⟶ (N).obj C) :
    ConstHom (simplexFunctor (SSet.stdSimplex.map α ≫ e)) := by
  have h : simplexFunctor (SSet.stdSimplex.map α ≫ e) =
      (SimplicialThickening.functor α.toOrderHom.uliftMap).comp SSet.{u} (simplexFunctor e) := by
    change SSet.yonedaEquiv _ = ((N).obj C).map α.op (SSet.yonedaEquiv e)
    exact (NatTrans.naturality_apply e α.op (SSet.yonedaEquiv (𝟙 _)))
  rw [h]
  exact (constHom_edge _).precomp _

private theorem simplexFunctor_comp {C D : SmallSimplicialCategory.{u}} {n : ℕ}
    (g : (Δ[n] : SSet.{u}) ⟶ (N).obj C) (F : C ⟶ D) :
    simplexFunctor (g ≫ (N).map F) = (simplexFunctor g).comp SSet.{u} F := by
  rfl

private theorem constHom_liftedTriangle {P Q : SSet.{u}} (a : (P ⊗ Q : SSet.{u}) _⦋0⦌) :
    ConstHom (simplexFunctor (lift (SSet.const a) (𝟙 (Δ[2] : SSet.{u})) ≫ liftedTriangle P Q)) := by
  let g := lift (SSet.const a) (𝟙 (Δ[2] : SSet.{u})) ≫ liftedTriangle P Q
  have h₁ : ConstHom (simplexFunctor (g ≫ (N).map (incl P Q) ≫ (N).map (pr₁ (W P) (W Q)))) := by
    have : g ≫ (N).map (incl P Q) ≫ (N).map (pr₁ (W P) (W Q)) =
        SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ lift (SSet.const a.1) (𝟙 _) ≫
          coherentHomCylinder (C := W P) (src P) (tgt P) := by
      rw [Category.assoc, liftedTriangle_spec_assoc, productTriangle_first]
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coherentHomCylinder _ _) ?_).trans (Category.assoc _ _ _))
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp] <;> rfl
    rw [this]
    exact constHom_of_edge _ _
  have h₂ : ConstHom (simplexFunctor (g ≫ (N).map (incl P Q) ≫ (N).map (pr₂ (W P) (W Q)))) := by
    have : g ≫ (N).map (incl P Q) ≫ (N).map (pr₂ (W P) (W Q)) =
        SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ lift (SSet.const a.2) (𝟙 _) ≫
          coherentHomCylinder (C := W Q) (src Q) (tgt Q) := by
      rw [Category.assoc, liftedTriangle_spec_assoc, productTriangle_second]
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ coherentHomCylinder _ _) ?_).trans (Category.assoc _ _ _))
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp] <;> rfl
    rw [this]
    exact constHom_of_edge _ _
  intro i j m p q
  exact Prod.ext (h₁ i j m p q) (h₂ i j m p q)

/-- At a pair of points, the family of coherent triangles has constant maps of morphism spaces. -/
private theorem constHom_coherentCompositionPrism {P Q : SSet.{u}} {C : SmallSimplicialCategory.{u}}
    {a b c : C} (f : P ⟶ (a ⟶[SSet.{u}] b)) (g : Q ⟶ (b ⟶[SSet.{u}] c))
    (z : (P ⊗ Q : SSet.{u}) _⦋0⦌) :
    ConstHom (simplexFunctor (lift (SSet.const z) (𝟙 (Δ[2] : SSet.{u})) ≫
      coherentCompositionPrism f g)) := by
  rw [coherentCompositionPrism, ← Category.assoc, simplexFunctor_comp]
  exact (constHom_liftedTriangle z).comp _

private abbrev L := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
private abbrev cmp := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}

/-- A simplex of the coherent nerve of the lifted category with constant maps of morphism spaces
gives a strict simplex of the ∞-category of spaces. -/
private theorem exists_strict_of_constHom {n : ℕ} (g : (Δ[n] : SSet.{u + 1}) ⟶ (N).obj L.{u})
    (h : ConstHom (simplexFunctor g)) :
    ∃ c : ComposableArrows KanCat.{u} n,
      SSet.yonedaEquiv (g ≫ cmp.{u}.hom) =
        (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋n⦌) c := by
  let σ : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) KanCat.{u} :=
    SSet.yonedaEquiv (g ≫ cmp.{u}.hom)
  have hE : (uliftOrdinalEnrichedFunctor.{u, u + 1} n).comp SSet.{u + 1} (simplexFunctor g) =
      enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) σ :=
    (nerveSimplexEquiv_transport KanCat.{u} (op ⦋n⦌) (SSet.yonedaEquiv g)).symm.trans
      (congrArg _ (SSet.yonedaEquiv_comp g cmp.{u}.hom).symm)
  have h' : ConstHom (enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) σ) := by
    rw [← hE]
    exact h.precomp _
  obtain ⟨c, hc⟩ := exists_ordinaryChainSimplex_eq σ fun i j m p q ↦
    congrArg ULift.down (h' i j m ⟨p⟩ ⟨q⟩)
  exact ⟨c, hc.symm.trans (ordinaryToSimplicialNerve_app (C := KanCat.{u}) (op ⦋n⦌) c).symm⟩

/-! ### Strict triangles -/

/-- The triangle of `spaces` given by two composable maps of Kan complexes. -/
def spacesTriangleOfHom {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X) :
    SSet.Edge.CompStruct (spacesEdgeOfHom f) (spacesEdgeOfHom g) (spacesEdgeOfHom (f ≫ g)) :=
  SSet.Edge.CompStruct.mk
    ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 2 _).symm.trans
      (congrArg _ (nerve.δ₂_mk₂_eq f g)))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _).symm.trans
      (congrArg _ (nerve.δ₀_mk₂_eq f g)))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 1 _).symm.trans
      (congrArg _ (nerve.δ₁_mk₂_eq f g)))

/-- A `2`-simplex which is the image of a chain is determined by its first and its last edge. -/
private theorem eq_spacesTriangleOfHom {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X)
    {s : spaces.{u} _⦋2⦌} (h : ∃ c, s = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c)
    (h₂ : spaces.{u}.δ 2 s = (spacesEdgeOfHom f).edge)
    (h₀ : spaces.{u}.δ 0 s = (spacesEdgeOfHom g).edge) : s = (spacesTriangleOfHom f g).simplex := by
  obtain ⟨c, rfl⟩ := h
  obtain ⟨A', B', X', f', g', rfl⟩ := ComposableArrows.mk₂_surjective c
  have e₂ := (spacesTriangleOfHom f' g').d₂.symm.trans h₂
  have e₀ := (spacesTriangleOfHom f' g').d₀.symm.trans h₀
  obtain rfl : A' = A := spaces.vertexEquiv.symm.injective
    ((spacesEdgeOfHom f').src_eq.symm.trans ((congrArg _ e₂).trans (spacesEdgeOfHom f).src_eq))
  obtain rfl : B' = B := spaces.vertexEquiv.symm.injective
    ((spacesEdgeOfHom f').tgt_eq.symm.trans ((congrArg _ e₂).trans (spacesEdgeOfHom f).tgt_eq))
  obtain rfl : X' = X := spaces.vertexEquiv.symm.injective
    ((spacesEdgeOfHom g').tgt_eq.symm.trans ((congrArg _ e₀).trans (spacesEdgeOfHom g).tgt_eq))
  obtain rfl : f' = f := by
    simpa using congrArg spacesHom (SSet.Edge.ext e₂)
  obtain rfl : g' = g := by
    simpa using congrArg spacesHom (SSet.Edge.ext e₀)
  rfl

/-! ### Families of composable maps -/

/-- The point of the space of maps given by a map. -/
def mapPoint {A X : KanCat.{u}} (f : A ⟶ X) :
    ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X.obj)) _⦋0⦌ :=
  ULift.up (homVertex f.hom)

/-- The tautological family of maps from `A` to `X`, with parameters in the space of maps. -/
def spacesMapFamily (A X : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X.obj) ⊗ Δ[1] ⟶ spaces.{u} :=
  cylinderFamilyPrism (pointedRightCylinder A X)

/-- At a map `f`, the tautological family is the edge of `f`. -/
theorem lift_const_mapPoint_spacesMapFamily {A X : KanCat.{u}} (f : A ⟶ X) :
    lift (SSet.const (mapPoint f)) (𝟙 _) ≫ spacesMapFamily A X =
      SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge := by
  have h := cylinderFamilyPrism_spacesHom (T := Δ[1]) (spacesEdgeOfHom f)
  rw [spacesHom_spacesEdgeOfHom, cylinderFamilyPrism_precomp] at h
  have h' := congrArg (lift (𝟙 _) (𝟙 _) ≫ ·) h
  simp only [lift_whiskerRight_assoc, Category.id_comp, lift_snd_assoc] at h'
  exact h'

/-- The family of all pairs of composable maps `A ⟶ B ⟶ X`. -/
def spacesCompositionFamily (A B X : KanCat.{u}) :
    ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj B.obj) ⊗
      (SSet.uliftFunctor.{u + 1, u}).obj ((ihom B.obj).obj X.obj)) ⊗ Δ[2] ⟶ spaces.{u} :=
  coherentCompositionPrism (C := L) (a := A) (b := B) (c := X) (𝟙 _) (𝟙 _) ≫ cmp.hom

/-- The first side of the family of pairs of maps `(f, g)` is the family of the maps `f`. -/
theorem spacesCompositionFamily_first (A B X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 2) ≫ spacesCompositionFamily A B X =
      (fst _ _ ▷ Δ[1]) ≫ spacesMapFamily A B := by
  rw [spacesMapFamily, spacesRightCylinder_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cmp.{u}.hom)
    (coherentCompositionPrism_first (C := L.{u}) (a := A) (b := B) (c := X) (𝟙 _) (𝟙 _))).trans ?_)
  rw [Category.comp_id]
  exact Category.assoc _ _ _

/-- The second side of the family of pairs of maps `(f, g)` is the family of the maps `g`. -/
theorem spacesCompositionFamily_second (A B X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 0) ≫ spacesCompositionFamily A B X =
      (snd _ _ ▷ Δ[1]) ≫ spacesMapFamily B X := by
  rw [spacesMapFamily, spacesRightCylinder_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cmp.{u}.hom)
    (coherentCompositionPrism_second (C := L.{u}) (a := A) (b := B) (c := X) (𝟙 _) (𝟙 _))).trans ?_)
  rw [Category.comp_id]
  exact Category.assoc _ _ _

private theorem spacesCompositionFamily_long (A B X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 1) ≫ spacesCompositionFamily A B X =
      (@eComp SSet.{u + 1} _ _ L.{u} _ A B X ▷ Δ[1]) ≫ spacesMapFamily A X := by
  rw [spacesMapFamily, spacesRightCylinder_eq]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ cmp.{u}.hom)
    (coherentCompositionPrism_long (C := L.{u}) (a := A) (b := B) (c := X) (𝟙 _) (𝟙 _))).trans ?_)
  rw [id_tensorHom_id, Category.id_comp]
  exact Category.assoc _ _ _

private theorem face {B : SSet.{u}} (b : B _⦋0⦌) {n : ℕ} (i : Fin (n + 2)) :
    SSet.stdSimplex.δ i ≫ lift (SSet.const b) (𝟙 (Δ[n + 1] : SSet.{u})) =
      lift (SSet.const b) (𝟙 _) ≫ (B ◁ SSet.stdSimplex.δ i) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]

/-- The pair of points given by two composable maps. -/
private def mapPointPair {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X) :
    ((SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj B.obj) ⊗
      (SSet.uliftFunctor.{u + 1, u}).obj ((ihom B.obj).obj X.obj) : SSet.{u + 1}) _⦋0⦌ :=
  (mapPoint f, mapPoint g)

/-- At a pair of maps, the family of composable maps is the strict triangle of the two maps. -/
private theorem lift_const_spacesCompositionFamily {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X) :
    lift (SSet.const (mapPointPair f g)) (𝟙 _) ≫ spacesCompositionFamily A B X =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom f g).simplex := by
  rw [Equiv.eq_symm_apply]
  apply eq_spacesTriangleOfHom
  · rw [spacesCompositionFamily, ← Category.assoc]
    exact exists_strict_of_constHom _ (constHom_coherentCompositionPrism _ _ _)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply,
      ← lift_const_mapPoint_spacesMapFamily, ← Category.assoc, face, Category.assoc,
      spacesCompositionFamily_first, lift_whiskerRight_assoc, SSet.const_comp]
    rfl
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Equiv.eq_symm_apply,
      ← lift_const_mapPoint_spacesMapFamily, ← Category.assoc, face, Category.assoc,
      spacesCompositionFamily_second, lift_whiskerRight_assoc, SSet.const_comp]
    rfl

/-- Precomposition with `f : A ⟶ B` on the spaces of maps to `X`. -/
def mapPrecomp {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom B.obj).obj X.obj) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj ((ihom A.obj).obj X.obj) :=
  (SSet.uliftFunctor.{u + 1, u}).map ((MonoidalClosed.pre f.hom).app X.obj)

/-- The family of the maps `A ⟶ B ⟶ X` for a fixed map `f : A ⟶ B`. -/
def spacesPrecompFamily {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj ((ihom B.obj).obj X.obj) ⊗ Δ[2] ⟶ spaces.{u} :=
  (lift (SSet.const (mapPoint f)) (𝟙 _) ▷ Δ[2]) ≫ spacesCompositionFamily A B X

/-- The first side of the family for a fixed map `f` is constant at `f`. -/
theorem spacesPrecompFamily_first {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 2) ≫ spacesPrecompFamily f X =
      snd _ _ ≫ SSet.yonedaEquiv.symm (spacesEdgeOfHom f).edge := by
  rw [spacesPrecompFamily, whisker_exchange_assoc, spacesCompositionFamily_first,
    ← comp_whiskerRight_assoc, lift_fst, ← lift_const_mapPoint_spacesMapFamily, ← Category.assoc]
  congr 1

/-- The second side of the family for a fixed map `f` is the family of all maps `B ⟶ X`. -/
theorem spacesPrecompFamily_second {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 0) ≫ spacesPrecompFamily f X = spacesMapFamily B X := by
  rw [spacesPrecompFamily, whisker_exchange_assoc, spacesCompositionFamily_second,
    ← comp_whiskerRight_assoc, lift_snd, id_whiskerRight, Category.id_comp]

/-- At a map `g`, the family is the strict triangle of `f` and `g`. -/
theorem lift_const_spacesPrecompFamily {A B X : KanCat.{u}} (f : A ⟶ B) (g : B ⟶ X) :
    lift (SSet.const (mapPoint g)) (𝟙 _) ≫ spacesPrecompFamily f X =
      SSet.yonedaEquiv.symm (spacesTriangleOfHom f g).simplex := by
  rw [← lift_const_spacesCompositionFamily, spacesPrecompFamily, lift_whiskerRight_assoc,
    comp_lift, SSet.comp_const, Category.comp_id]
  rfl

private theorem lift_const_homVertex_comp {A B : SSet.{u}} (f : A ⟶ B) (X : SSet.{u}) :
    lift (SSet.const (homVertex f)) (𝟙 _) ≫ MonoidalClosed.comp A B X =
      (MonoidalClosed.pre f).app X := by
  apply uncurry_injective
  have h : A ◁ lift (SSet.const (homVertex f)) (𝟙 ((ihom B).obj X)) ≫ (α_ _ _ _).inv =
      lift (fst _ _ ≫ lift (𝟙 A) (SSet.const (homVertex f))) (snd _ _) := by
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    · simp
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq, uncurry_pre,
    reassoc_of% h, lift_whiskerRight_assoc, Category.assoc, lift_homVertex_ev]
  congr 1

private theorem lift_const_mapPoint_eComp {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    lift (SSet.const (mapPoint f)) (𝟙 _) ≫ @eComp SSet.{u + 1} _ _ L.{u} _ A B X =
      mapPrecomp f X := by
  let U := SSet.uliftFunctor.{u + 1, u}
  have hc : @eComp SSet.{u + 1} _ _ L.{u} _ A B X =
      Functor.LaxMonoidal.μ U ((ihom A.obj).obj B.obj) ((ihom B.obj).obj X.obj) ≫
        U.map (MonoidalClosed.comp A.obj B.obj X.obj) := by with_unfolding_all rfl
  let a := lift (SSet.const (homVertex f.hom)) (𝟙 ((ihom B.obj).obj X.obj))
  have hμ : lift (SSet.const (mapPoint f)) (𝟙 _) ≫
      Functor.LaxMonoidal.μ U ((ihom A.obj).obj B.obj) ((ihom B.obj).obj X.obj) = U.map a := by
    let c := CartesianMonoidalCategory.prodComparisonIso U ((ihom A.obj).obj B.obj)
      ((ihom B.obj).obj X.obj)
    apply (cancel_mono c.hom).1
    rw [Category.assoc, show Functor.LaxMonoidal.μ U _ _ = c.inv from
      Functor.Monoidal.μ_of_cartesianMonoidalCategory _ _ _, c.inv_hom_id, Category.comp_id]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, show c.hom ≫ fst _ _ = _ from
          CartesianMonoidalCategory.prodComparison_fst _ _ _,
        ← CategoryTheory.Functor.map_comp, lift_fst, lift_fst]
      rfl
    · rw [Category.assoc, show c.hom ≫ snd _ _ = _ from
          CartesianMonoidalCategory.prodComparison_snd _ _ _,
        ← CategoryTheory.Functor.map_comp, lift_snd, lift_snd, CategoryTheory.Functor.map_id]
  rw [mapPrecomp, ← lift_const_homVertex_comp, CategoryTheory.Functor.map_comp, ← hμ, hc]
  exact (Category.assoc _ _ _).symm

/-- The long side of the family for a fixed map `f` is the family of all maps `A ⟶ X`, pulled back
along precomposition with `f`. -/
theorem spacesPrecompFamily_long {A B : KanCat.{u}} (f : A ⟶ B) (X : KanCat.{u}) :
    (_ ◁ SSet.stdSimplex.δ 1) ≫ spacesPrecompFamily f X =
      (mapPrecomp f X ▷ Δ[1]) ≫ spacesMapFamily A X := by
  rw [spacesPrecompFamily, whisker_exchange_assoc, spacesCompositionFamily_long]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ spacesMapFamily A X) ?_)
  exact (comp_whiskerRight _ _ _).symm.trans
    (congrArg (· ▷ (Δ[1] : SSet.{u + 1})) (lift_const_mapPoint_eComp f X))

end

end HigherToposTheory
