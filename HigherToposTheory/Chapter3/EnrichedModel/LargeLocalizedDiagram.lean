module

public import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLift
public import HigherToposTheory.Chapter3.EnrichedModel.UnconditionalChunkLimits

/-!
# Universe-enlarged large-category form of HTT Corollary A.3.6.18

[HTT Corollary A.3.6.18](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=923), April 9, 2017,
printed p. 905; Hub `#3707`.

Building on PR `#2161` (`LocalizedChunkLimits`) and `UnconditionalChunkLimits` (which removes
the cofibrancy assumption on `C_a`), this module constructs the large pushout diagram
`a ↦ (J_!(𝒜_f^{C_a}))[W_a⁻¹]` in `Aᵒᵖ ⥤ Cat_{S'}` for a universe-enlarging strong monoidal
functor `J : S ⥤ S'` (`Small.{max w v} 𝒜`), proves that for the transported attachment
`liftLocalizationInterval J i` it is the exact `Cardinal.lift.{v, w} κ`-filtered colimit of the
lifted chunk localizations over any cofinal subposet `𝒦` of simultaneous chunks
(`isColimit_largeLocalizedDiagram_pointwise`), and proves that this transported pushout diagram
exhibits a homotopy limit at `⊤`
(`IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit`) for any enlargement `(S', J)`
that preserves `w`-small homotopy limit cones at `⊤` and admits a `w`-small stability cardinal
in `Aᵒᵖ ⥤ Cat_{S'}`.

Recognizing the transported attachment `liftLocalizationInterval J i` as an actual HTT Notation
A.3.5.1 localization interval in `Cat_{S'}` (and comparing to an arbitrary A.3.5.1 localization
interval in `Cat_{S'}`) requires separate cofibration and weak-equivalence preservation
comparisons; see `TransportedLocalizationInterval.lean`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomotopicalAlgebra
  MorphismProperty Opposite
open Functor.LaxMonoidal
open HigherToposTheory.EnrichedChunk HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedModel.DiagramCurrying
open HigherToposTheory.WeakExponentialLimit

namespace HigherToposTheory.EnrichedModel

noncomputable section

universe w v u u' a

attribute [local instance] enrichedCategory

set_option backward.isDefEq.respectTransparency false

/-! ### Smallness in the enlarged universe `max w v` -/

section Smallness

/-- Any type in `Type w` is `max w v`-small. -/
theorem small_max_left (X : Type w) : Small.{max w v} X :=
  ⟨ULift.{v, w} X, ⟨Equiv.ulift.symm⟩⟩

/-- When `𝒜` is `max w v`-small and `C : EnrichedCat.{w, u, w} S`, the diagram category
`EnrichedFunctorCategory S C 𝒜` is `max w v`-small. -/
theorem small_enrichedFunctorCategory {S : Type u} [Category.{w} S] [MonoidalCategory S]
    (C : EnrichedCat.{w, u, w} S) (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜]
    [Small.{max w v} 𝒜] :
    Small.{max w v} (EnrichedFunctorCategory S C 𝒜) := by
  have : Small.{max w v} C := small_max_left.{w, v} C
  have (X Y : S) : Small.{max w v} (X ⟶ Y) := small_max_left.{w, v} (X ⟶ Y)
  refine small_of_injective
    (f := fun F : EnrichedFunctorCategory S C 𝒜 ↦
      (⟨F.toEnrichedFunctor.obj, F.toEnrichedFunctor.map⟩ :
        Σ obj : C → 𝒜, ∀ x y : C, (x ⟶[S] y) ⟶ (obj x ⟶[S] obj y))) ?_
  intro F G h
  rcases F with ⟨Fobj, Fmap, _, _⟩
  rcases G with ⟨Gobj, Gmap, _, _⟩
  simp only [Sigma.mk.injEq] at h
  rcases h with ⟨rfl, hmap⟩
  cases eq_of_heq hmap
  rfl

/-- When `𝒜` is `max w v`-small, `ObjectProperty 𝒜` is `max w v`-small. -/
theorem small_objectProperty {𝒜 : Type a} [Category.{w} 𝒜] [Small.{max w v} 𝒜] :
    Small.{max w v} (ObjectProperty 𝒜) := by
  refine ⟨Shrink.{max w v} 𝒜 → Prop, ⟨?_⟩⟩
  let e := equivShrink.{max w v} 𝒜
  exact
    { toFun := fun P x ↦ P (e.symm x)
      invFun := fun Q X ↦ Q (e X)
      left_inv := fun P ↦ by ext X; simp [e]
      right_inv := fun Q ↦ by funext x; simp [e] }

end Smallness

/-! ### `Cardinal.lift.{v, w} κ`-filteredness of `Shrink.{max w v}` -/

section FilteredLift

/-- If a category `𝒞` is `κ`-filtered (`κ : Cardinal.{w}`) and `Small.{max w v} 𝒞`, then its
`max w v`-small model `Shrink.{max w v} 𝒞` (with the transported category structure) is
`Cardinal.lift.{v, w} κ`-filtered. -/
theorem isCardinalFiltered_of_equivalence_lift {𝒞 : Type*} [Category 𝒞]
    {𝒟 : Type (max w v)} [SmallCategory 𝒟] (e : 𝒟 ≌ 𝒞)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalFiltered 𝒞 κ] :
    letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
    IsCardinalFiltered 𝒟 (Cardinal.lift.{v, w} κ) := by
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  refine ⟨fun {J} _ F hJ ↦ ?_⟩
  have hsmallArrow : Small.{w} (Arrow J) := by
    have hlt : Cardinal.mk (Arrow J) < Cardinal.lift.{v, w} κ :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ
    obtain ⟨β, -, hβ⟩ := Cardinal.lt_lift_iff.1 hlt
    have heq : Cardinal.mk (Arrow J) = Cardinal.mk (ULift.{v, w} β.out) := by
      rw [Cardinal.mk_uLift, Cardinal.mk_out]
      exact hβ.symm
    obtain ⟨eA⟩ := Cardinal.eq.1 heq
    exact ⟨β.out, ⟨eA.trans Equiv.ulift⟩⟩
  have hsmallObj : Small.{w} J :=
    small_of_injective (f := fun j : J ↦ CategoryTheory.Arrow.mk (𝟙 j)) fun j j' h ↦
      congrArg Comma.left h
  have hsmallHom (x y : J) : Small.{w} (x ⟶ y) :=
    small_of_injective (f := fun f : x ⟶ y ↦ CategoryTheory.Arrow.mk f) fun f g h ↦ by
      cases h; rfl
  let J₀ := Shrink.{w} J
  let : SmallCategory J₀ :=
    { Hom := fun x y ↦ Shrink.{w} ((equivShrink.{w} J).symm x ⟶ (equivShrink.{w} J).symm y)
      id := fun x ↦ equivShrink.{w} _ (𝟙 _)
      comp := fun f g ↦ equivShrink.{w} _ ((equivShrink.{w} _).symm f ≫ (equivShrink.{w} _).symm g)
      id_comp := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.id_comp, Equiv.apply_symm_apply]
      comp_id := fun f ↦ by simp only [Equiv.symm_apply_apply, Category.comp_id, Equiv.apply_symm_apply]
      assoc := fun f g h ↦ by simp only [Equiv.symm_apply_apply, Category.assoc] }
  let eqJ : J₀ ⥤ J :=
    { obj := (equivShrink.{w} J).symm
      map := fun f ↦ (equivShrink.{w} _).symm f
      map_id := fun x ↦ by exact (equivShrink.{w} _).symm_apply_apply _
      map_comp := fun f g ↦ by exact (equivShrink.{w} _).symm_apply_apply _ }
  let invJ : J ⥤ J₀ :=
    { obj := equivShrink.{w} J
      map := fun {x y} f ↦ equivShrink.{w} _ (eqToHom ((equivShrink.{w} J).symm_apply_apply x) ≫
        f ≫ eqToHom ((equivShrink.{w} J).symm_apply_apply y).symm)
      map_id := fun x ↦ by
        change equivShrink.{w} _ _ = equivShrink.{w} _ (𝟙 _)
        simp
      map_comp := fun {x y z} f g ↦ by
        change equivShrink.{w} _ _ = equivShrink.{w} _ _
        simp only [Equiv.symm_apply_apply, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp] }
  have hArrowEquiv : Arrow J₀ ≃ Arrow J :=
    { toFun := fun f ↦ CategoryTheory.Arrow.mk (eqJ.map f.hom)
      invFun := fun f ↦ CategoryTheory.Arrow.mk (invJ.map f.hom)
      left_inv := fun ⟨x, y, f⟩ ↦ by
        have hx : (equivShrink.{w} J) ((equivShrink.{w} J).symm x) = x :=
          (equivShrink.{w} J).apply_symm_apply x
        have hy : (equivShrink.{w} J) ((equivShrink.{w} J).symm y) = y :=
          (equivShrink.{w} J).apply_symm_apply y
        refine CategoryTheory.Arrow.ext hx hy ?_
        change invJ.map (eqJ.map f) = eqToHom hx ≫ f ≫ eqToHom hy.symm
        apply (equivShrink.{w} _).symm.injective
        change eqJ.map (invJ.map (eqJ.map f)) = eqJ.map (eqToHom hx ≫ f ≫ eqToHom hy.symm)
        rw [eqJ.map_comp, eqJ.map_comp, eqToHom_map, eqToHom_map]
        dsimp only [eqJ, invJ]
        simp only [Equiv.symm_apply_apply]
        rfl
      right_inv := fun ⟨x, y, f⟩ ↦ by
        have hx : (equivShrink.{w} J).symm ((equivShrink.{w} J) x) = x :=
          (equivShrink.{w} J).symm_apply_apply x
        have hy : (equivShrink.{w} J).symm ((equivShrink.{w} J) y) = y :=
          (equivShrink.{w} J).symm_apply_apply y
        refine CategoryTheory.Arrow.ext hx hy ?_
        change eqJ.map (invJ.map f) = eqToHom hx ≫ f ≫ eqToHom hy.symm
        dsimp only [eqJ, invJ]
        exact (equivShrink.{w} _).symm_apply_apply _ }
  have hJ₀ : HasCardinalLT (Arrow J₀) κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt]
    have hlt : Cardinal.lift.{v, w} (Cardinal.mk (Arrow J₀)) < Cardinal.lift.{v, w} κ := by
      rw [← Cardinal.mk_uLift, Cardinal.mk_congr (Equiv.ulift.trans hArrowEquiv)]
      exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hJ
    exact Cardinal.lift_lt.1 hlt
  have hcoc : Nonempty (Cocone (eqJ ⋙ F ⋙ e.functor)) :=
    IsCardinalFiltered.nonempty_cocone (eqJ ⋙ F ⋙ e.functor) hJ₀
  obtain ⟨c⟩ := hcoc
  refine ⟨{
    pt := e.inverse.obj c.pt
    ι :=
      { app := fun j ↦ e.unit.app (F.obj j) ≫
          e.inverse.map (e.functor.map (F.map (eqToHom ((equivShrink.{w} J).symm_apply_apply j).symm)) ≫
            c.ι.app (equivShrink.{w} J j))
        naturality := fun j k f ↦ by
          dsimp only [Functor.const_obj_obj, Functor.const_obj_map]
          rw [Category.comp_id]
          have hnat := e.unit.naturality (F.map f)
          dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
          rw [reassoc_of% hnat, ← e.inverse.map_comp, ← Category.assoc, ← e.functor.map_comp,
            ← F.map_comp]
          have hw := c.w (invJ.map f)
          dsimp only [Functor.comp_obj, Functor.comp_map, eqJ, invJ] at hw
          simp only [Equiv.symm_apply_apply] at hw
          have hcomp : f ≫ eqToHom ((equivShrink.{w} J).symm_apply_apply k).symm =
              eqToHom ((equivShrink.{w} J).symm_apply_apply j).symm ≫
                (eqToHom ((equivShrink.{w} J).symm_apply_apply j) ≫ f ≫
                  eqToHom ((equivShrink.{w} J).symm_apply_apply k).symm) := by simp
          rw [hcomp, F.map_comp, e.functor.map_comp, Category.assoc, hw] } }⟩

end FilteredLift

/-! ### The large fibrant diagram categories `J_!(𝒜_f^{C_a})` and their localizations -/

section LargeDiagram

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [SymmetricCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  (J : S ⥤ S') [J.LaxMonoidal]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜]
  [Small.{max w v} 𝒜]

/-- The full subcategory of all projectively fibrant diagrams in `𝒜^C`. -/
abbrev allFibrantDiagrams (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    ObjectProperty (EnrichedFunctorCategory S C 𝒜) :=
  fibrantPart (diagramsIn S C (⊤ : ObjectProperty 𝒜))

omit [SymmetricCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S] in
/-- `allFibrantDiagrams C` is `max w v`-small whenever `𝒜` is `max w v`-small. -/
theorem small_allFibrantDiagrams (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    Small.{max w v} (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory := by
  have : Small.{max w v} (EnrichedFunctorCategory S C 𝒜) :=
    small_enrichedFunctorCategory.{w, v} C 𝒜
  exact small_of_injective (f := ObjectProperty.FullSubcategory.obj)
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl

/-- The `S'`-enrichment on `Shrink.{max w v} (𝒜_f^C)` obtained by applying `J : S ⥤ S'` to the
original `S`-enriched hom objects of `𝒜_f^C`. -/
@[instance_reducible]
def largeFibrantEnrichment (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    letI := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
    EnrichedCategory S'
      (Shrink.{max w v} (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory) := by
  letI := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  let e := equivShrink.{max w v} (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory
  exact
    { Hom := fun x y ↦ J.obj ((e.symm x).obj ⟶[S] (e.symm y).obj)
      id := fun x ↦ ε J ≫ J.map (eId S (e.symm x).obj)
      comp := fun x y z ↦ μ J _ _ ≫ J.map (eComp S (e.symm x).obj (e.symm y).obj (e.symm z).obj)
      id_comp := fun x y ↦ by
        rw [comp_whiskerRight_assoc, μ_natural_left_assoc,
          Functor.LaxMonoidal.left_unitality_inv_assoc, ← J.map_comp, ← J.map_comp, e_id_comp,
          J.map_id]
      comp_id := fun x y ↦ by
        rw [MonoidalCategory.whiskerLeft_comp_assoc, μ_natural_right_assoc,
          Functor.LaxMonoidal.right_unitality_inv_assoc, ← J.map_comp, ← J.map_comp, e_comp_id,
          J.map_id]
      assoc := fun x y z t ↦ by
        rw [comp_whiskerRight_assoc, MonoidalCategory.whiskerLeft_comp_assoc,
          μ_natural_left_assoc, μ_natural_right_assoc,
          ← Functor.LaxMonoidal.associativity_inv_assoc, ← J.map_comp, ← J.map_comp, ← J.map_comp,
          e_assoc] }

/-- The large `S'`-enriched category `J_!(𝒜_f^C)` of all projectively fibrant diagrams `C ⟶ 𝒜`. -/
def largeFibrantDiagram (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    EnrichedCat.{max w v, u', max w v} S' :=
  letI := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  @EnrichedCat.of S' _ _
    (Shrink.{max w v} (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory)
    (largeFibrantEnrichment J C)

/-- Recover the original projectively fibrant diagram in `𝒜^C` from an object of
`largeFibrantDiagram J C`. -/
def largeOriginalObject {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) :
    (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
  letI := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  (equivShrink.{max w v} _).symm x

/-- Embed a projectively fibrant diagram in `𝒜^C` into `largeFibrantDiagram J C`. -/
def toLargeFibrantObject {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (X : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory) :
    largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C :=
  letI := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  equivShrink.{max w v} _ X

@[simp]
theorem largeOriginalObject_toLargeFibrantObject {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (X : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory) :
    largeOriginalObject J (toLargeFibrantObject J X) = X := by
  have := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  exact (equivShrink.{max w v} _).symm_apply_apply X

@[simp]
theorem toLargeFibrantObject_largeOriginalObject {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) :
    toLargeFibrantObject J (largeOriginalObject J x) = x := by
  have := small_allFibrantDiagrams.{w, v} (S := S) (𝒜 := 𝒜) C
  exact (equivShrink.{max w v} _).apply_symm_apply x

theorem eqToHom_largeFibrant {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    {x₁ x₂ y₁ y₂ : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C}
    (hx : x₁ = x₂) (hy : y₁ = y₂) :
    eqToHom (congrArg₂ (fun p q : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ↦ p ⟶[S'] q) hx hy) =
    J.map (eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦
      p.obj ⟶[S] q.obj) (congrArg (largeOriginalObject J) hx) (congrArg (largeOriginalObject J) hy))) := by
  subst hx hy
  exact (J.map_id _).symm

/-- The `max w v`-small index type of weak equivalences in `𝒜_f^C`. -/
abbrev LargeWeakEquivalence (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] : Type (max w v) :=
  Σ (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C),
    ULift.{v, w} { f : (largeOriginalObject J x).obj ⟶ (largeOriginalObject J y).obj //
      weakEquivalences (EnrichedFunctorCategory S C 𝒜) f }

/-- Two `LargeWeakEquivalence`s are equal when their endpoints and enriched hom morphisms agree. -/
theorem largeWeakEquivalence_eq {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    {w₁ w₂ : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C}
    (hx : w₁.1 = w₂.1) (hy : w₁.2.1 = w₂.2.1)
    (hf : eHomEquiv S w₁.2.2.down.1 ≫
      eqToHom (congrArg₂ (fun p q : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ↦
        (largeOriginalObject J p).obj ⟶[S] (largeOriginalObject J q).obj) hx hy) =
      eHomEquiv S w₂.2.2.down.1) : w₁ = w₂ := by
  rcases w₁ with ⟨x₁, y₁, ⟨f₁, hf₁⟩⟩
  rcases w₂ with ⟨x₂, y₂, ⟨f₂, hf₂⟩⟩
  dsimp only at hx hy hf
  subst hx hy
  simp only [eqToHom_refl, Category.comp_id] at hf
  have : f₁ = f₂ := (eHomEquiv S).injective hf
  subst this
  rfl

end LargeDiagram

section LargeEnrichedHelpers

variable {S : Type u} [Category.{w} S] [MonoidalCategory S]
  [SymmetricCategory S] [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜]

theorem eId_eqToHom_allFibrant {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    {X Y : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory} (h : X = Y) :
    eId S X.obj ≫ eqToHom (congrArg₂
      (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦ p.obj ⟶[S] q.obj) h h) =
    eId S Y.obj := by
  subst h
  exact Category.comp_id _

theorem eComp_eqToHom_allFibrant {C : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂) :
    eComp S X₁.obj Y₁.obj Z₁.obj ≫ eqToHom (congrArg₂
      (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦ p.obj ⟶[S] q.obj) hX hZ) =
    (eqToHom (congrArg₂
      (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦ p.obj ⟶[S] q.obj) hX hY) ⊗ₘ
     eqToHom (congrArg₂
      (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦ p.obj ⟶[S] q.obj) hY hZ)) ≫
    eComp S X₂.obj Y₂.obj Z₂.obj := by
  subst hX hY hZ
  simp

end LargeEnrichedHelpers

section LargeDiagramFunctor

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [MonoidalCategory S] [MonoidalCategory S']
  [SymmetricCategory S] [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [MonoidalClosed S]
  (J : S ⥤ S') [J.LaxMonoidal]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  [Small.{max w v} 𝒜]

/-- Restriction `J_!(𝒜_f^C) ⟶ J_!(𝒜_f^{C'})` along `p : C' ⟶ C`. -/
def largeRestriction (hAe : IsEnrichedModelCategory S 𝒜)
    {C C' : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜) (p : C' ⟶ C) :
    largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ⟶ largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C' := by
  let R := restrictFull (enrichedRestriction 𝒜 p)
    (enrichedRestriction_mem_fibrantPart hAe (⊤ : ObjectProperty 𝒜) hP hP' p)
  refine
    { obj := fun x ↦ toLargeFibrantObject J (R.obj (largeOriginalObject J x))
      map := fun x y ↦ J.map (R.map (largeOriginalObject J x) (largeOriginalObject J y) ≫
        eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory ↦
          p.obj ⟶[S] q.obj)
          (largeOriginalObject_toLargeFibrantObject J _).symm
          (largeOriginalObject_toLargeFibrantObject J _).symm))
      map_id := fun x ↦ ?_
      map_comp := fun x y z ↦ ?_ }
  · change (ε J ≫ J.map (eId S (largeOriginalObject J x).obj)) ≫ J.map _ =
      ε J ≫ J.map (eId S (largeOriginalObject J _).obj)
    rw [Category.assoc, ← J.map_comp]
    congr 2
    have h : eId S (largeOriginalObject J x).obj ≫
        R.map (largeOriginalObject J x) (largeOriginalObject J x) =
        eId S (R.obj (largeOriginalObject J x)).obj := R.map_id (largeOriginalObject J x)
    rw [← Category.assoc, h]
    exact eId_eqToHom_allFibrant (largeOriginalObject_toLargeFibrantObject J _).symm
  · change (μ J _ _ ≫ J.map (eComp S _ _ _)) ≫ J.map _ =
      (J.map _ ⊗ₘ J.map _) ≫ μ J _ _ ≫ J.map (eComp S _ _ _)
    rw [Category.assoc, ← J.map_comp, μ_natural_assoc, ← J.map_comp]
    congr 2
    have h : eComp S (largeOriginalObject J x).obj (largeOriginalObject J y).obj
        (largeOriginalObject J z).obj ≫
        R.map (largeOriginalObject J x) (largeOriginalObject J z) =
        (R.map (largeOriginalObject J x) (largeOriginalObject J y) ⊗ₘ
          R.map (largeOriginalObject J y) (largeOriginalObject J z)) ≫
        eComp S (R.obj (largeOriginalObject J x)).obj (R.obj (largeOriginalObject J y)).obj
          (R.obj (largeOriginalObject J z)).obj :=
      R.map_comp (largeOriginalObject J x) (largeOriginalObject J y) (largeOriginalObject J z)
    rw [← Category.assoc]
    change (eComp S (largeOriginalObject J x).obj (largeOriginalObject J y).obj
        (largeOriginalObject J z).obj ≫
        R.map (largeOriginalObject J x) (largeOriginalObject J z)) ≫ eqToHom _ = _
    rw [h, Category.assoc,
      eComp_eqToHom_allFibrant (largeOriginalObject_toLargeFibrantObject J _).symm
        (largeOriginalObject_toLargeFibrantObject J _).symm
        (largeOriginalObject_toLargeFibrantObject J _).symm,
      tensorHom_comp_tensorHom_assoc]
    rfl

theorem largeRestriction_id (hAe : IsEnrichedModelCategory S 𝒜)
    {C : EnrichedCat.{w, u, w} S} [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) :
    largeRestriction.{w, v} J hAe hP hP (𝟙 C) = 𝟙 _ := by
  have he : enrichedRestriction 𝒜 (𝟙 C) = EnrichedFunctor.id S _ := enrichedRestriction_id
  have hobj : ∀ x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C,
      (largeRestriction.{w, v} J hAe hP hP (𝟙 C)).obj x = x := fun x ↦ by
    dsimp only [largeRestriction, restrictFull]
    have h1 : (⟨(enrichedRestriction 𝒜 (𝟙 C)).obj (largeOriginalObject J x).obj,
        enrichedRestriction_mem_fibrantPart hAe ⊤ hP hP (𝟙 C) _ (largeOriginalObject J x).property⟩ :
        (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory) = largeOriginalObject J x := by
      apply ObjectProperty.FullSubcategory.ext
      exact congrArg (fun F : EnrichedFunctor S _ _ ↦ F.obj (largeOriginalObject J x).obj) he
    rw [h1, toLargeFibrantObject_largeOriginalObject]
  refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
  change J.map _ ≫ eqToHom _ = 𝟙 _
  rw [eqToHom_largeFibrant J (hobj x) (hobj y), ← J.map_comp, Category.assoc, eqToHom_trans]
  have hmap : ∀ {F : EnrichedFunctor S (EnrichedFunctorCategory S C 𝒜) (EnrichedFunctorCategory S C 𝒜)}
      (hF : F = EnrichedFunctor.id S _),
      F.map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫
        eqToHom (by rw [hF]; rfl) = 𝟙 _ := by
    intro F hF
    subst hF
    exact Category.comp_id _
  change J.map ((enrichedRestriction 𝒜 (𝟙 C)).map (largeOriginalObject J x).obj
    (largeOriginalObject J y).obj ≫ eqToHom _) = 𝟙 _
  rw [hmap he, J.map_id]

theorem largeRestriction_comp (hAe : IsEnrichedModelCategory S 𝒜)
    {C C' C'' : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C'' 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜)
    (hP'' : IsProjectiveModel S C'' 𝒜) (q : C'' ⟶ C') (p : C' ⟶ C) :
    largeRestriction.{w, v} J hAe hP hP' p ≫ largeRestriction.{w, v} J hAe hP' hP'' q =
      largeRestriction.{w, v} J hAe hP hP'' (q ≫ p) := by
  have he : enrichedRestriction 𝒜 (q ≫ p) =
      (enrichedRestriction 𝒜 p).comp S (enrichedRestriction 𝒜 q) :=
    (enrichedRestriction_comp q p).symm
  have hobj : ∀ x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C,
      (largeRestriction.{w, v} J hAe hP' hP'' q).obj
        ((largeRestriction.{w, v} J hAe hP hP' p).obj x) =
      (largeRestriction.{w, v} J hAe hP hP'' (q ≫ p)).obj x := fun x ↦ by
    dsimp only [largeRestriction, restrictFull]
    apply congrArg (toLargeFibrantObject J)
    apply ObjectProperty.FullSubcategory.ext
    dsimp only
    rw [largeOriginalObject_toLargeFibrantObject, he]
    rfl
  refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
  change (J.map _ ≫ J.map _) ≫ eqToHom _ = J.map _
  rw [eqToHom_largeFibrant J (hobj x) (hobj y), ← J.map_comp, ← J.map_comp]
  congr 1
  dsimp only [largeRestriction, restrictFull]
  have hcast : ∀ {X₁ X₂ Y₁ Y₂ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂),
      eqToHom (congrArg₂ (fun u w : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory ↦
        u.obj ⟶[S] w.obj) hX hY) ≫ (enrichedRestriction 𝒜 q).map X₂.obj Y₂.obj =
      (enrichedRestriction 𝒜 q).map X₁.obj Y₁.obj ≫
        eqToHom (congrArg₂ (fun u w : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory ↦
          (enrichedRestriction 𝒜 q).obj u.obj ⟶[S] (enrichedRestriction 𝒜 q).obj w.obj) hX hY) := by
    intro X₁ X₂ Y₁ Y₂ hX hY
    subst X₂ Y₂
    simp
  let X₁ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory :=
    ⟨(enrichedRestriction 𝒜 p).obj (largeOriginalObject J x).obj,
      enrichedRestriction_mem_fibrantPart hAe ⊤ hP hP' p _ (largeOriginalObject J x).property⟩
  let Y₁ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory :=
    ⟨(enrichedRestriction 𝒜 p).obj (largeOriginalObject J y).obj,
      enrichedRestriction_mem_fibrantPart hAe ⊤ hP hP' p _ (largeOriginalObject J y).property⟩
  simp only [Category.assoc]
  rw [reassoc_of% (hcast (largeOriginalObject_toLargeFibrantObject J X₁).symm
    (largeOriginalObject_toLargeFibrantObject J Y₁).symm), eqToHom_trans, eqToHom_trans]
  have hcmp : ∀ {F : EnrichedFunctor S (EnrichedFunctorCategory S C 𝒜) (EnrichedFunctorCategory S C'' 𝒜)}
      (hF : F = (enrichedRestriction 𝒜 p).comp S (enrichedRestriction 𝒜 q))
      {T : S}
      (h1 : (((enrichedRestriction 𝒜 p).comp S (enrichedRestriction 𝒜 q)).obj (largeOriginalObject J x).obj ⟶[S]
        ((enrichedRestriction 𝒜 p).comp S (enrichedRestriction 𝒜 q)).obj (largeOriginalObject J y).obj) = T)
      (h2 : (F.obj (largeOriginalObject J x).obj ⟶[S] F.obj (largeOriginalObject J y).obj) = T),
      (enrichedRestriction 𝒜 p).map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫
        (enrichedRestriction 𝒜 q).map _ _ ≫ eqToHom h1 =
      F.map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫ eqToHom h2 := by
    intro F hF T h1 h2
    subst hF
    rw [← Category.assoc]
    rfl
  exact hcmp he _ _

/-- The family of morphisms `[1]_{S'} ⟶ J_!(𝒜_f^C)` corresponding to the weak equivalences of
`𝒜_f^C`. -/
def largeFamily [HasInitial S']
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C) :
    walkingArrow (𝟙_ S') ⟶ largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C :=
  WalkingArrow.desc (𝟙_ S') w.1 w.2.1 (ε J ≫ J.map (eHomEquiv S w.2.2.down.1))

/-- Map a weak equivalence of `𝒜_f^C` along restriction `p : C' ⟶ C`. -/
def largeWeakEquivalenceMap (hAe : IsEnrichedModelCategory S 𝒜)
    {C C' : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜) (p : C' ⟶ C)
    (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C) :
    LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C' := by
  let X' : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory :=
    ⟨(enrichedRestriction 𝒜 p).obj (largeOriginalObject J w.1).obj,
      enrichedRestriction_mem_fibrantPart hAe ⊤ hP hP' p _ (largeOriginalObject J w.1).property⟩
  let Y' : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory :=
    ⟨(enrichedRestriction 𝒜 p).obj (largeOriginalObject J w.2.1).obj,
      enrichedRestriction_mem_fibrantPart hAe ⊤ hP hP' p _ (largeOriginalObject J w.2.1).property⟩
  let x' := toLargeFibrantObject J X'
  let y' := toLargeFibrantObject J Y'
  let f' : (largeOriginalObject J x').obj ⟶ (largeOriginalObject J y').obj :=
    (eHomEquiv S (C := EnrichedFunctorCategory S C' 𝒜)).symm
      (eHomEquiv S w.2.2.down.1 ≫
        (enrichedRestriction 𝒜 p).map (largeOriginalObject J w.1).obj (largeOriginalObject J w.2.1).obj ≫
        eqToHom (congrArg₂ (fun q r : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory ↦
          q.obj ⟶[S] r.obj)
          (largeOriginalObject_toLargeFibrantObject J X').symm
          (largeOriginalObject_toLargeFibrantObject J Y').symm))
  have hf' : weakEquivalences (EnrichedFunctorCategory S C' 𝒜) f' := by
    have hbase : weakEquivalences (EnrichedFunctorCategory S C' 𝒜)
        ((eHomEquiv S (C := EnrichedFunctorCategory S C' 𝒜)).symm
          (eHomEquiv S w.2.2.down.1 ≫
            (enrichedRestriction 𝒜 p).map (largeOriginalObject J w.1).obj
              (largeOriginalObject J w.2.1).obj)) := by
      have hw : ∀ c, weakEquivalences 𝒜 (component w.2.2.down.1 c) :=
        (congrFun (congrFun (congrFun hP.weakEquivalences_eq _) _) w.2.2.down.1).mp w.2.2.down.2
      rw [hP'.weakEquivalences_eq]
      intro c
      have hc := hw (p.obj c)
      rw [component_eHomEquiv_symm]
      change weakEquivalences 𝒜 ((eHomEquiv S).symm
        ((eHomEquiv S w.2.2.down.1 ≫ restrictionMap 𝒜 p _ _) ≫
          diagramEnrichedHomProjection (p.comp S _) (p.comp S _) c))
      rw [Category.assoc, restrictionMap_projection]
      have hcomp : component ((eHomEquiv S).symm (eHomEquiv S w.2.2.down.1)) (p.obj c) =
          (eHomEquiv S).symm (eHomEquiv S w.2.2.down.1 ≫
            diagramEnrichedHomProjection (largeOriginalObject J w.1).obj.toEnrichedFunctor
              (largeOriginalObject J w.2.1).obj.toEnrichedFunctor (p.obj c)) :=
        component_eHomEquiv_symm (eHomEquiv S w.2.2.down.1) (p.obj c)
      rw [Equiv.symm_apply_apply] at hcomp
      exact hcomp ▸ hc
    have haux : ∀ {A B : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory}
        (hA : X' = A) (hB : Y' = B),
        weakEquivalences (EnrichedFunctorCategory S C' 𝒜)
          ((eHomEquiv S (C := EnrichedFunctorCategory S C' 𝒜)).symm
            (eHomEquiv S w.2.2.down.1 ≫
              (enrichedRestriction 𝒜 p).map (largeOriginalObject J w.1).obj
                (largeOriginalObject J w.2.1).obj ≫
              eqToHom (congrArg₂ (fun q r : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C').FullSubcategory ↦
                q.obj ⟶[S] r.obj) hA hB))) := by
      intro A B hA hB
      subst hA hB
      simpa only [eqToHom_refl, Category.comp_id] using hbase
    exact haux (largeOriginalObject_toLargeFibrantObject J X').symm
      (largeOriginalObject_toLargeFibrantObject J Y').symm
  exact ⟨x', y', ULift.up ⟨f', hf'⟩⟩

theorem largeFamily_map [HasInitial S']
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
    (hAe : IsEnrichedModelCategory S 𝒜) {C C' : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜) (p : C' ⟶ C)
    (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C) :
    largeFamily J C' (largeWeakEquivalenceMap J hAe hP hP' p w) =
      largeFamily J C w ≫ largeRestriction.{w, v} J hAe hP hP' p := by
  refine WalkingArrow.ext (𝟙_ S') rfl rfl ?_
  change (ε J ≫ J.map (eHomEquiv S _)) ≫ 𝟙 _ =
    (ε J ≫ J.map (eHomEquiv S w.2.2.down.1)) ≫ J.map _
  rw [Category.comp_id, Category.assoc, ← J.map_comp]
  dsimp only [largeWeakEquivalenceMap, largeRestriction, restrictFull]
  congr 2
  exact Equiv.apply_symm_apply _ _

/-- The contravariant functor `a ↦ J_!(𝒜_f^{C_a})` in `Aᵒᵖ ⥤ Cat_{S'}`. -/
def largeFibrantFunctor (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜) :
    Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S' where
  obj a := largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J (C.obj a.unop)
  map f := largeRestriction.{w, v} J hAe (hP _) (hP _) (C.map f.unop)
  map_id a := by
    change largeRestriction.{w, v} J hAe (hP a.unop) (hP a.unop) (C.map (𝟙 a.unop)) = _
    rw [C.map_id]
    exact largeRestriction_id J hAe (hP a.unop)
  map_comp f g := by
    change largeRestriction.{w, v} J hAe (hP _) (hP _) (C.map (g.unop ≫ f.unop)) = _
    rw [C.map_comp]
    exact (largeRestriction_comp J hAe (hP _) (hP _) (hP _) (C.map g.unop) (C.map f.unop)).symm

/-- **The large localized diagram `a ↦ (J_!(𝒜_f^{C_a}))[W_a⁻¹]` of printed HTT Corollary A.3.6.18**
in `Aᵒᵖ ⥤ Cat_{S'}`. -/
def largeLocalizedDiagram [HasInitial S']
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E' : EnrichedCat.{max w v, u', max w v} S'} (i' : walkingArrow (𝟙_ S') ⟶ E') :
    Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S' :=
  localizationDiagram i' (largeFibrantFunctor.{w, v} J hAe C hP)
    (fun a ↦ LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J (C.obj a.unop))
    (fun a ↦ largeFamily J (C.obj a.unop))
    (fun {a b} f w ↦ largeWeakEquivalenceMap J hAe (hP a.unop) (hP b.unop) (C.map f.unop) w)
    (fun {a b} f w ↦ largeFamily_map J hAe (hP a.unop) (hP b.unop) (C.map f.unop) w)
    (fun a w ↦ by
      have hid := largeRestriction_id.{w, v} J hAe (hP a.unop)
      have he : enrichedRestriction 𝒜 (C.map (𝟙 a.unop)) = EnrichedFunctor.id S _ := by
        rw [C.map_id]; exact enrichedRestriction_id
      rcases w with ⟨x, y, ⟨f, hf⟩⟩
      have hx : (largeRestriction.{w, v} J hAe (hP a.unop) (hP a.unop) (C.map (𝟙 a.unop))).obj x = x := by
        rw [C.map_id, hid]; rfl
      have hy : (largeRestriction.{w, v} J hAe (hP a.unop) (hP a.unop) (C.map (𝟙 a.unop))).obj y = y := by
        rw [C.map_id, hid]; rfl
      refine largeWeakEquivalence_eq J hx hy ?_
      dsimp only [largeWeakEquivalenceMap]
      rw [Equiv.apply_symm_apply, Category.assoc, Category.assoc, eqToHom_trans]
      have hmap : ∀ {F : EnrichedFunctor S (EnrichedFunctorCategory S (C.obj a.unop) 𝒜)
            (EnrichedFunctorCategory S (C.obj a.unop) 𝒜)} (hF : F = EnrichedFunctor.id S _)
          (h1 : (F.obj (largeOriginalObject J x).obj ⟶[S] F.obj (largeOriginalObject J y).obj) =
            ((largeOriginalObject J x).obj ⟶[S] (largeOriginalObject J y).obj)),
          F.map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫ eqToHom h1 = 𝟙 _ := by
        intro F hF h1
        subst hF
        exact Category.comp_id _
      exact (congrArg (eHomEquiv S f ≫ ·) (hmap he _)).trans (Category.comp_id _))
    (fun {a b c} f g w ↦ by
      have hcomp := largeRestriction_comp.{w, v} J hAe (hP a.unop) (hP b.unop) (hP c.unop)
        (C.map g.unop) (C.map f.unop)
      have he : enrichedRestriction 𝒜 (C.map (f ≫ g).unop) =
          (enrichedRestriction 𝒜 (C.map f.unop)).comp S (enrichedRestriction 𝒜 (C.map g.unop)) := by
        change enrichedRestriction 𝒜 (C.map (g.unop ≫ f.unop)) = _
        rw [C.map_comp]
        exact (enrichedRestriction_comp (C.map g.unop) (C.map f.unop)).symm
      rcases w with ⟨x, y, ⟨φ, hφ⟩⟩
      have hres : largeRestriction.{w, v} J hAe (hP a.unop) (hP c.unop) (C.map (f ≫ g).unop) =
          largeRestriction.{w, v} J hAe (hP a.unop) (hP b.unop) (C.map f.unop) ≫
            largeRestriction.{w, v} J hAe (hP b.unop) (hP c.unop) (C.map g.unop) := by
        change largeRestriction.{w, v} J hAe (hP a.unop) (hP c.unop) (C.map (g.unop ≫ f.unop)) = _
        rw [C.map_comp, hcomp]
      have hx : (largeRestriction.{w, v} J hAe (hP a.unop) (hP c.unop) (C.map (f ≫ g).unop)).obj x =
          (largeRestriction.{w, v} J hAe (hP b.unop) (hP c.unop) (C.map g.unop)).obj
            ((largeRestriction.{w, v} J hAe (hP a.unop) (hP b.unop) (C.map f.unop)).obj x) := by
        rw [hres]; rfl
      have hy : (largeRestriction.{w, v} J hAe (hP a.unop) (hP c.unop) (C.map (f ≫ g).unop)).obj y =
          (largeRestriction.{w, v} J hAe (hP b.unop) (hP c.unop) (C.map g.unop)).obj
            ((largeRestriction.{w, v} J hAe (hP a.unop) (hP b.unop) (C.map f.unop)).obj y) := by
        rw [hres]; rfl
      refine largeWeakEquivalence_eq J hx hy ?_
      dsimp only [largeWeakEquivalenceMap]
      simp only [Equiv.apply_symm_apply, Category.assoc, eqToHom_trans]
      have hcast : ∀ {X₁ X₂ Y₁ Y₂ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj b.unop)).FullSubcategory}
          (hX : X₁ = X₂) (hY : Y₁ = Y₂),
          eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj b.unop)).FullSubcategory ↦
            p.obj ⟶[S] q.obj) hX hY) ≫ (enrichedRestriction 𝒜 (C.map g.unop)).map X₂.obj Y₂.obj =
          (enrichedRestriction 𝒜 (C.map g.unop)).map X₁.obj Y₁.obj ≫
            eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj b.unop)).FullSubcategory ↦
              (enrichedRestriction 𝒜 (C.map g.unop)).obj p.obj ⟶[S]
                (enrichedRestriction 𝒜 (C.map g.unop)).obj q.obj) hX hY) := by
        intro X₁ X₂ Y₁ Y₂ hX hY
        subst X₂ Y₂
        simp
      let X₁ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj b.unop)).FullSubcategory :=
        ⟨(enrichedRestriction 𝒜 (C.map f.unop)).obj (largeOriginalObject J x).obj,
          enrichedRestriction_mem_fibrantPart hAe ⊤ (hP a.unop) (hP b.unop) (C.map f.unop) _
            (largeOriginalObject J x).property⟩
      let Y₁ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj b.unop)).FullSubcategory :=
        ⟨(enrichedRestriction 𝒜 (C.map f.unop)).obj (largeOriginalObject J y).obj,
          enrichedRestriction_mem_fibrantPart hAe ⊤ (hP a.unop) (hP b.unop) (C.map f.unop) _
            (largeOriginalObject J y).property⟩
      rw [reassoc_of% (hcast (largeOriginalObject_toLargeFibrantObject J X₁).symm
        (largeOriginalObject_toLargeFibrantObject J Y₁).symm), eqToHom_trans]
      have hcmp : ∀ {F : EnrichedFunctor S (EnrichedFunctorCategory S (C.obj a.unop) 𝒜)
            (EnrichedFunctorCategory S (C.obj c.unop) 𝒜)}
          (hF : F = (enrichedRestriction 𝒜 (C.map f.unop)).comp S (enrichedRestriction 𝒜 (C.map g.unop)))
          {T : S}
          (h1 : (F.obj (largeOriginalObject J x).obj ⟶[S] F.obj (largeOriginalObject J y).obj) = T)
          (h2 : (((enrichedRestriction 𝒜 (C.map f.unop)).comp S (enrichedRestriction 𝒜 (C.map g.unop))).obj
            (largeOriginalObject J x).obj ⟶[S]
            ((enrichedRestriction 𝒜 (C.map f.unop)).comp S (enrichedRestriction 𝒜 (C.map g.unop))).obj
              (largeOriginalObject J y).obj) = T),
          F.map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫ eqToHom h1 =
          (enrichedRestriction 𝒜 (C.map f.unop)).map (largeOriginalObject J x).obj (largeOriginalObject J y).obj ≫
            (enrichedRestriction 𝒜 (C.map g.unop)).map _ _ ≫ eqToHom h2 := by
        intro F hF T h1 h2
        subst hF
        rw [← Category.assoc]
        rfl
      exact congrArg (eHomEquiv S φ ≫ ·) (hcmp he _ _))

@[reassoc (attr := simp)]
theorem toEnrichedLocalization_largeLocalizedDiagram_map [HasInitial S']
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E' : EnrichedCat.{max w v, u', max w v} S'} (i' : walkingArrow (𝟙_ S') ⟶ E')
    {a b : Aᵒᵖ} (f : a ⟶ b) :
    toEnrichedLocalization i' (largeFamily (𝒜 := 𝒜) J (C.obj a.unop)) ≫
        (largeLocalizedDiagram.{w, v} J hAe C hP i').map f =
      largeRestriction.{w, v} J hAe (hP a.unop) (hP b.unop) (C.map f.unop) ≫
        toEnrichedLocalization i' (largeFamily (𝒜 := 𝒜) J (C.obj b.unop)) := by
  dsimp only [largeLocalizedDiagram, localizationDiagram]
  exact toEnrichedLocalization_desc _ _ _

@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_largeLocalizedDiagram_map [HasInitial S']
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
    [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
    [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
    (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E' : EnrichedCat.{max w v, u', max w v} S'} (i' : walkingArrow (𝟙_ S') ⟶ E')
    {a b : Aᵒᵖ} (f : a ⟶ b) (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J (C.obj a.unop)) :
    enrichedLocalizationCell i' (largeFamily (𝒜 := 𝒜) J (C.obj a.unop)) w ≫
        (largeLocalizedDiagram.{w, v} J hAe C hP i').map f =
      enrichedLocalizationCell i' (largeFamily (𝒜 := 𝒜) J (C.obj b.unop))
        (largeWeakEquivalenceMap J hAe (hP a.unop) (hP b.unop) (C.map f.unop) w) := by
  dsimp only [largeLocalizedDiagram, localizationDiagram]
  exact enrichedLocalizationCell_desc _ _ _ w

end LargeDiagramFunctor

/-! ### Exact colimit over a cofinal subposet of chunks -/

section ExactColimit

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S]
  [MonoidalCategory S']
  [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [HasColimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [HasPushouts (EnrichedCat.{w, u, w} S)]
  [HasInitial S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
  (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]
  {𝒜 : Type a} [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
  [Small.{max w v} 𝒜]

/-- The canonical enriched inclusion `J_!(U_f^C) ⟶ J_!(𝒜_f^C)` for a small full subcategory `U`. -/
def chunkToLarge (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C U)) ⟶
      largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C where
  obj x := toLargeFibrantObject J
    ⟨(originalObject S _ x.down).obj, fun _ ↦ trivial, (originalObject S _ x.down).property.2⟩
  map x y := J.map (eqToHom (congrArg₂
    (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦ p.obj ⟶[S] q.obj)
    (largeOriginalObject_toLargeFibrantObject J
      ⟨(originalObject S _ x.down).obj, fun _ ↦ trivial, (originalObject S _ x.down).property.2⟩).symm
    (largeOriginalObject_toLargeFibrantObject J
      ⟨(originalObject S _ y.down).obj, fun _ ↦ trivial, (originalObject S _ y.down).property.2⟩).symm))
  map_id x := by
    let X : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
      ⟨(originalObject S _ x.down).obj, fun _ ↦ trivial, (originalObject S _ x.down).property.2⟩
    change (ε J ≫ J.map (eId S X.obj)) ≫ J.map _ =
      ε J ≫ J.map (eId S (largeOriginalObject J (toLargeFibrantObject J X)).obj)
    rw [Category.assoc, ← J.map_comp]
    congr 2
    exact eId_eqToHom_allFibrant (largeOriginalObject_toLargeFibrantObject J X).symm
  map_comp x y z := by
    let X : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
      ⟨(originalObject S _ x.down).obj, fun _ ↦ trivial, (originalObject S _ x.down).property.2⟩
    let Y : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
      ⟨(originalObject S _ y.down).obj, fun _ ↦ trivial, (originalObject S _ y.down).property.2⟩
    let Z : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
      ⟨(originalObject S _ z.down).obj, fun _ ↦ trivial, (originalObject S _ z.down).property.2⟩
    change (μ J _ _ ≫ J.map (eComp S X.obj Y.obj Z.obj)) ≫ J.map _ =
      (J.map _ ⊗ₘ J.map _) ≫ μ J _ _ ≫ J.map (eComp S (largeOriginalObject J (toLargeFibrantObject J X)).obj
        (largeOriginalObject J (toLargeFibrantObject J Y)).obj
        (largeOriginalObject J (toLargeFibrantObject J Z)).obj)
    rw [Category.assoc, ← J.map_comp, μ_natural_assoc, ← J.map_comp]
    congr 2
    exact eComp_eqToHom_allFibrant (largeOriginalObject_toLargeFibrantObject J X).symm
      (largeOriginalObject_toLargeFibrantObject J Y).symm
      (largeOriginalObject_toLargeFibrantObject J Z).symm

/-- Map a weak equivalence of `U_f^C` to the corresponding weak equivalence of `𝒜_f^C`. -/
def chunkWeakEquivalenceToLarge (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C := by
  let X₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
    ⟨(originalObject S _ (x.1.obj WalkingArrow.Obj.source)).obj, fun _ ↦ trivial,
      (originalObject S _ (x.1.obj WalkingArrow.Obj.source)).property.2⟩
  let Y₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
    ⟨(originalObject S _ (x.1.obj WalkingArrow.Obj.target)).obj, fun _ ↦ trivial,
      (originalObject S _ (x.1.obj WalkingArrow.Obj.target)).property.2⟩
  let xs : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C := toLargeFibrantObject J X₀
  let xt : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C := toLargeFibrantObject J Y₀
  let m : 𝟙_ S ⟶ (X₀.obj ⟶[S] Y₀.obj) := x.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target
  let f : (largeOriginalObject J xs).obj ⟶ (largeOriginalObject J xt).obj :=
    (eHomEquiv S (C := EnrichedFunctorCategory S C 𝒜)).symm
      (m ≫ eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦
          p.obj ⟶[S] q.obj)
          (largeOriginalObject_toLargeFibrantObject J X₀).symm
          (largeOriginalObject_toLargeFibrantObject J Y₀).symm))
  have hf : weakEquivalences (EnrichedFunctorCategory S C 𝒜) f := by
    have hwe : ∀ {A B : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory}
        (hA : X₀ = A) (hB : Y₀ = B),
        weakEquivalences (EnrichedFunctorCategory S C 𝒜)
          ((eHomEquiv S (C := EnrichedFunctorCategory S C 𝒜)).symm
            (m ≫ eqToHom (congrArg₂
              (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦
                p.obj ⟶[S] q.obj) hA hB))) := by
      intro A B hA hB
      subst hA hB
      simpa only [eqToHom_refl, Category.comp_id, smallModelArrow] using x.2
    exact hwe (largeOriginalObject_toLargeFibrantObject J X₀).symm
      (largeOriginalObject_toLargeFibrantObject J Y₀).symm
  exact ⟨xs, xt, ULift.up ⟨f, hf⟩⟩

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S] [HasColimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [HasPushouts (EnrichedCat.{w, u, w} S)]
  [HasPushouts (EnrichedCat.{max w v, u', max w v} S')] [ModelCategory 𝒜] in
theorem chunkToLarge_family (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    liftLocalizationFamily.{w, v} J (chunkFamily U C) (ULift.up x) ≫ chunkToLarge.{w, v} J U C =
      largeFamily (𝒜 := 𝒜) J C (chunkWeakEquivalenceToLarge.{w, v} J U C x) := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  refine WalkingArrow.ext (𝟙_ S') rfl rfl ?_
  change ((ε J ≫ J.map (x.1.map WalkingArrow.Obj.source WalkingArrow.Obj.target)) ≫
      J.map _) ≫ 𝟙 _ =
    ε J ≫ J.map (eHomEquiv S _)
  rw [Category.comp_id, Category.assoc, ← J.map_comp]
  dsimp only [chunkWeakEquivalenceToLarge]
  congr 2
  exact (Equiv.apply_symm_apply _ _).symm

omit [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{0, 0} S] [HasColimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [HasPushouts (EnrichedCat.{w, u, w} S)]
  [HasInitial S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
  [PreservesColimitsOfSize.{w, w} J] [ModelCategory 𝒜] in
theorem chunkToLarge_chunkInclusion {U U' : ObjectProperty 𝒜} [Small.{w} U.FullSubcategory]
    [Small.{w} U'.FullSubcategory] (C : EnrichedCat.{w, u, w} S)
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U') :
    (changeBaseLift.{w, v} J).map (chunkInclusion C h) ≫ chunkToLarge.{w, v} J U' C =
      chunkToLarge.{w, v} J U C := by
  have hobj : ∀ x : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C U)),
      (chunkToLarge.{w, v} J U' C).obj (((changeBaseLift.{w, v} J).map (chunkInclusion C h)).obj x) =
      (chunkToLarge.{w, v} J U C).obj x := fun x ↦ by
    dsimp only [chunkToLarge, changeBaseLift]
    apply congrArg (toLargeFibrantObject J)
    apply ObjectProperty.FullSubcategory.ext
    let X' : (fibrantPart (diagramsIn S C U')).FullSubcategory :=
      ⟨(originalObject S _ x.down).obj, fun c ↦ h _ ((originalObject S _ x.down).property.1 c),
        (originalObject S _ x.down).property.2⟩
    exact congrArg (ObjectProperty.FullSubcategory.obj (P := fibrantPart (diagramsIn S C U')))
      ((equivShrink.{w} (fibrantPart (diagramsIn S C U')).FullSubcategory).symm_apply_apply X')
  refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
  change (J.map ((chunkInclusion C h).map x.down y.down) ≫ (chunkToLarge.{w, v} J U' C).map _ _) ≫
      eqToHom _ = (chunkToLarge.{w, v} J U C).map x y
  dsimp only [chunkToLarge]
  rw [eqToHom_largeFibrant J (hobj x) (hobj y), ← J.map_comp, ← J.map_comp]
  congr 1
  dsimp only [chunkInclusion, smallMap, restrictFull, EnrichedFunctor.id, transportHom]
  simp only [Category.assoc, eqToHom_trans]
  exact Category.id_comp _

omit [HasLimitsOfSize.{0, 0} S] [HasColimitsOfSize.{w, w} S]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X)]
  [∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [HasPushouts (EnrichedCat.{w, u, w} S)]
  [HasInitial S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [HasPushouts (EnrichedCat.{max w v, u', max w v} S')]
  [PreservesColimitsOfSize.{w, w} J] in
theorem chunkToLarge_chunkRestriction (hAe : IsEnrichedModelCategory S 𝒜)
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    {C C' : EnrichedCat.{w, u, w} S}
    [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    [ModelCategory (EnrichedFunctorCategory S C' 𝒜)]
    (hP : IsProjectiveModel S C 𝒜) (hP' : IsProjectiveModel S C' 𝒜) (p : C' ⟶ C) :
    (changeBaseLift.{w, v} J).map (chunkRestriction hAe U hP hP' p) ≫
        chunkToLarge.{w, v} J U C' =
      chunkToLarge.{w, v} J U C ≫ largeRestriction.{w, v} J hAe hP hP' p := by
  have hobj : ∀ x : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C U)),
      (chunkToLarge.{w, v} J U C').obj
        (((changeBaseLift.{w, v} J).map (chunkRestriction hAe U hP hP' p)).obj x) =
      (largeRestriction.{w, v} J hAe hP hP' p).obj ((chunkToLarge.{w, v} J U C).obj x) := fun x ↦ by
    dsimp only [chunkToLarge, chunkRestriction, smallMap, restrictFull, largeRestriction,
      changeBaseLift]
    apply congrArg (toLargeFibrantObject J)
    apply ObjectProperty.FullSubcategory.ext
    dsimp only
    rw [largeOriginalObject_toLargeFibrantObject]
    exact congrArg (ObjectProperty.FullSubcategory.obj (P := fibrantPart (diagramsIn S C' U)))
      ((equivShrink.{w} (fibrantPart (diagramsIn S C' U)).FullSubcategory).symm_apply_apply _)
  refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
  change (J.map ((chunkRestriction hAe U hP hP' p).map x.down y.down) ≫
      (chunkToLarge.{w, v} J U C').map _ _) ≫ eqToHom _ =
    (chunkToLarge.{w, v} J U C).map x y ≫ (largeRestriction.{w, v} J hAe hP hP' p).map _ _
  dsimp only [chunkToLarge, largeRestriction]
  rw [eqToHom_largeFibrant J (hobj x) (hobj y), ← J.map_comp, ← J.map_comp, ← J.map_comp]
  congr 1
  dsimp only [chunkRestriction, smallMap, restrictFull, transportHom]
  have hcast : ∀ {X₁ X₂ Y₁ Y₂ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory}
      (hX : X₁ = X₂) (hY : Y₁ = Y₂),
      eqToHom (congrArg₂ (fun u v : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦
        u.obj ⟶[S] v.obj) hX hY) ≫ (enrichedRestriction 𝒜 p).map X₂.obj Y₂.obj =
      (enrichedRestriction 𝒜 p).map X₁.obj Y₁.obj ≫
        eqToHom (congrArg₂ (fun u v : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory ↦
          (enrichedRestriction 𝒜 p).obj u.obj ⟶[S] (enrichedRestriction 𝒜 p).obj v.obj) hX hY) := by
    intro X₁ X₂ Y₁ Y₂ hX hY
    subst X₂ Y₂
    simp
  let X₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
    ⟨(originalObject S _ x.down).obj, fun _ ↦ trivial, (originalObject S _ x.down).property.2⟩
  let Y₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory :=
    ⟨(originalObject S _ y.down).obj, fun _ ↦ trivial, (originalObject S _ y.down).property.2⟩
  simp only [Category.assoc]
  rw [reassoc_of% (hcast (largeOriginalObject_toLargeFibrantObject J X₀).symm
    (largeOriginalObject_toLargeFibrantObject J Y₀).symm), eqToHom_trans, eqToHom_trans,
    eqToHom_trans]

/-- The canonical comparison map `J_!(U_f^C[W_U⁻¹]) ⟶ (J_!(𝒜_f^C))[W⁻¹]` on localizations. -/
def chunkLocalizedToLarge {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    (changeBaseLift.{w, v} J).obj (enrichedLocalization i (chunkFamily U C)) ⟶
      enrichedLocalization (liftLocalizationInterval.{w, v} J i) (largeFamily (𝒜 := 𝒜) J C) := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  exact (changeBaseLift_enrichedLocalizationIso.{w, v} J i (chunkFamily U C)).hom ≫
    enrichedLocalizationDesc
      (chunkToLarge.{w, v} J U C ≫ toEnrichedLocalization _ (largeFamily (𝒜 := 𝒜) J C))
      (fun x ↦ enrichedLocalizationCell _ (largeFamily (𝒜 := 𝒜) J C)
        (chunkWeakEquivalenceToLarge.{w, v} J U C x.down))
      (fun x ↦ by
        rw [enrichedLocalizationCell_condition, ← chunkToLarge_family, Category.assoc])

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [(weakEquivalences S).IsMonoidal] [ModelCategory 𝒜] in
@[reassoc (attr := simp)]
theorem toEnrichedLocalization_chunkLocalizedToLarge
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)] :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    (changeBaseLift.{w, v} J).map (toEnrichedLocalization i (chunkFamily U C)) ≫
        chunkLocalizedToLarge.{w, v} J i U C =
      chunkToLarge.{w, v} J U C ≫
        toEnrichedLocalization (liftLocalizationInterval.{w, v} J i) (largeFamily J C) := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  dsimp only [chunkLocalizedToLarge]
  rw [toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_hom_assoc,
    toEnrichedLocalization_desc]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [(weakEquivalences S).IsMonoidal] [ModelCategory 𝒜] in
@[reassoc (attr := simp)]
theorem enrichedLocalizationCell_chunkLocalizedToLarge
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    (x : chunkWeakEquivalences S (diagramsIn S C U)) :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily U C) x) ≫
        chunkLocalizedToLarge.{w, v} J i U C =
      enrichedLocalizationCell (liftLocalizationInterval.{w, v} J i) (largeFamily J C)
        (chunkWeakEquivalenceToLarge.{w, v} J U C x) := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  dsimp only [chunkLocalizedToLarge]
  have hcell : (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily U C) x) ≫
      (changeBaseLift_enrichedLocalizationIso.{w, v} J i (chunkFamily U C)).hom =
      enrichedLocalizationCell (liftLocalizationInterval.{w, v} J i)
        (liftLocalizationFamily.{w, v} J (chunkFamily U C)) (ULift.up x) := by
    rw [← enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv J i (chunkFamily U C)
      (ULift.up x), Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← Category.assoc, hcell, enrichedLocalizationCell_desc]

omit [IsMonoidalModelCategory S] [HasLimitsOfSize.{0, 0} S]
  [(weakEquivalences S).IsMonoidal] [ModelCategory 𝒜] in
theorem chunkLocalizedToLarge_chunkInclusion
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    {U U' : ObjectProperty 𝒜} [Small.{w} U.FullSubcategory] [Small.{w} U'.FullSubcategory]
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)] (h : U ≤ U') :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    (changeBaseLift.{w, v} J).map (chunkLocalizationInclusion i C h) ≫
        chunkLocalizedToLarge.{w, v} J i U' C =
      chunkLocalizedToLarge.{w, v} J i U C := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  apply (cancel_epi (changeBaseLift_enrichedLocalizationIso.{w, v} J i (chunkFamily U C)).inv).1
  refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
  · rw [toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      ← Functor.map_comp_assoc, toEnrichedLocalization_chunkLocalizationInclusion,
      Functor.map_comp_assoc, toEnrichedLocalization_chunkLocalizedToLarge,
      toEnrichedLocalization_chunkLocalizedToLarge, ← Category.assoc,
      chunkToLarge_chunkInclusion]
  · rw [enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      ← Functor.map_comp_assoc, enrichedLocalizationCell_chunkLocalizationInclusion,
      enrichedLocalizationCell_chunkLocalizedToLarge,
      enrichedLocalizationCell_chunkLocalizedToLarge]
    congr 1
    refine largeWeakEquivalence_eq J ?_ ?_ ?_
    · exact congrArg (fun H : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C U)) ⟶
        largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ↦
        H.obj (ULift.up (x.down.1.obj WalkingArrow.Obj.source)))
        (chunkToLarge_chunkInclusion J C h)
    · exact congrArg (fun H : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C U)) ⟶
        largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ↦
        H.obj (ULift.up (x.down.1.obj WalkingArrow.Obj.target)))
        (chunkToLarge_chunkInclusion J C h)
    · dsimp only [chunkWeakEquivalenceToLarge]
      simp only [Equiv.apply_symm_apply, Category.assoc, eqToHom_trans]
      change (x.down.1.map _ _ ≫ (chunkInclusion C h).map _ _) ≫ eqToHom _ = _
      dsimp only [chunkInclusion, smallMap, restrictFull, EnrichedFunctor.id, transportHom]
      simp only [Category.assoc, eqToHom_trans]
      exact congrArg (_ ≫ ·) (Category.id_comp _)

omit [HasLimitsOfSize.{0, 0} S] [(weakEquivalences S).IsMonoidal] in
theorem chunkLocalizedToLarge_naturality (hAe : IsEnrichedModelCategory S 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (U : ObjectProperty 𝒜) [Small.{w} U.FullSubcategory]
    {A : Type w} [PartialOrder A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜) {a b : Aᵒᵖ} (f : a ⟶ b) :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    (changeBaseLift.{w, v} J).map ((chunkLocalizationDiagram hAe U i C hP).map f) ≫
        chunkLocalizedToLarge.{w, v} J i U (C.obj b.unop) =
      chunkLocalizedToLarge.{w, v} J i U (C.obj a.unop) ≫
        (largeLocalizedDiagram.{w, v} J hAe C hP (liftLocalizationInterval.{w, v} J i)).map f := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  apply (cancel_epi (changeBaseLift_enrichedLocalizationIso.{w, v} J i
    (chunkFamily U (C.obj a.unop))).inv).1
  refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
  · rw [toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      ← Functor.map_comp_assoc, toEnrichedLocalization_chunkLocalizationDiagram_map,
      Functor.map_comp_assoc, toEnrichedLocalization_chunkLocalizedToLarge,
      toEnrichedLocalization_chunkLocalizedToLarge_assoc,
      toEnrichedLocalization_largeLocalizedDiagram_map, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (chunkToLarge_chunkRestriction J hAe U (hP _) (hP _) (C.map f.unop))
  · rw [enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc,
      ← Functor.map_comp_assoc, enrichedLocalizationCell_chunkLocalizationDiagram_map,
      enrichedLocalizationCell_chunkLocalizedToLarge,
      enrichedLocalizationCell_chunkLocalizedToLarge_assoc,
      enrichedLocalizationCell_largeLocalizedDiagram_map]
    congr 1
    refine largeWeakEquivalence_eq J ?_ ?_ ?_
    · exact congrArg (fun H : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S (C.obj a.unop) U)) ⟶
        largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J (C.obj b.unop) ↦
        H.obj (ULift.up (x.down.1.obj WalkingArrow.Obj.source)))
        (chunkToLarge_chunkRestriction J hAe U (hP _) (hP _) (C.map f.unop))
    · exact congrArg (fun H : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S (C.obj a.unop) U)) ⟶
        largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J (C.obj b.unop) ↦
        H.obj (ULift.up (x.down.1.obj WalkingArrow.Obj.target)))
        (chunkToLarge_chunkRestriction J hAe U (hP _) (hP _) (C.map f.unop))
    · dsimp only [chunkWeakEquivalenceToLarge, largeWeakEquivalenceMap]
      simp only [Equiv.apply_symm_apply, Category.assoc, eqToHom_trans]
      change (x.down.1.map _ _ ≫ (chunkRestriction hAe U (hP _) (hP _) (C.map f.unop)).map _ _) ≫
        eqToHom _ = _
      dsimp only [chunkRestriction, smallMap, restrictFull, transportHom]
      have hcast : ∀ {X₁ X₂ Y₁ Y₂ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj a.unop)).FullSubcategory}
          (hX : X₁ = X₂) (hY : Y₁ = Y₂),
          eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj a.unop)).FullSubcategory ↦
            p.obj ⟶[S] q.obj) hX hY) ≫ (enrichedRestriction 𝒜 (C.map f.unop)).map X₂.obj Y₂.obj =
          (enrichedRestriction 𝒜 (C.map f.unop)).map X₁.obj Y₁.obj ≫
            eqToHom (congrArg₂ (fun p q : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj a.unop)).FullSubcategory ↦
              (enrichedRestriction 𝒜 (C.map f.unop)).obj p.obj ⟶[S]
                (enrichedRestriction 𝒜 (C.map f.unop)).obj q.obj) hX hY) := by
        intro X₁ X₂ Y₁ Y₂ hX hY
        subst X₂ Y₂
        simp
      let X₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj a.unop)).FullSubcategory :=
        ⟨(originalObject S _ (x.down.1.obj WalkingArrow.Obj.source)).obj, fun _ ↦ trivial,
          (originalObject S _ (x.down.1.obj WalkingArrow.Obj.source)).property.2⟩
      let Y₀ : (allFibrantDiagrams (S := S) (𝒜 := 𝒜) (C.obj a.unop)).FullSubcategory :=
        ⟨(originalObject S _ (x.down.1.obj WalkingArrow.Obj.target)).obj, fun _ ↦ trivial,
          (originalObject S _ (x.down.1.obj WalkingArrow.Obj.target)).property.2⟩
      simp only [Category.assoc]
      rw [reassoc_of% (hcast (largeOriginalObject_toLargeFibrantObject J X₀).symm
        (largeOriginalObject_toLargeFibrantObject J Y₀).symm), eqToHom_trans, eqToHom_trans]

/-- Given a directed family of small full subcategories `V : P → ObjectProperty 𝒜` (`P` a
preorder) such that every `w`-small subset of `𝒜` is contained in some `V p`, the cocone
`p ↦ J_!((V p)_f^C[W⁻¹]) ⟶ (J_!(𝒜_f^C))[W⁻¹]` is an exact colimit cocone in `Cat_{S'}`. -/
def isColimit_largeLocalizedDiagram_pointwise
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E)
    (C : EnrichedCat.{w, u, w} S) [ModelCategory (EnrichedFunctorCategory S C 𝒜)]
    {P : Type (max w v)} [Preorder P] (V : P → ObjectProperty 𝒜)
    [∀ p, Small.{w} (V p).FullSubcategory] (hV : Monotone V)
    (hdir : ∀ p q : P, ∃ r : P, p ≤ r ∧ q ≤ r)
    (hexhaust : ∀ (U : ObjectProperty 𝒜), Small.{w} U.FullSubcategory → ∃ p : P, U ≤ V p) :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    let D : P ⥤ EnrichedCat.{max w v, u', max w v} S' :=
      { obj := fun p ↦ (changeBaseLift.{w, v} J).obj (enrichedLocalization i (chunkFamily (V p) C))
        map := fun g ↦ (changeBaseLift.{w, v} J).map (chunkLocalizationInclusion i C (hV (leOfHom g)))
        map_id := fun p ↦ by
          rw [← (changeBaseLift.{w, v} J).map_id]
          congr 1
          refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
          · rw [toEnrichedLocalization_chunkLocalizationInclusion, chunkInclusion_refl,
              Category.id_comp, Category.comp_id]
          · rw [enrichedLocalizationCell_chunkLocalizationInclusion, Category.comp_id]
            congr 1
            refine Subtype.ext ?_
            change x.1 ≫ chunkInclusion C _ = x.1
            rw [chunkInclusion_refl, Category.comp_id]
        map_comp := fun {p q r} f g ↦ by
          rw [← (changeBaseLift.{w, v} J).map_comp]
          congr 1
          have hcomp : chunkInclusion C (hV (leOfHom f)) ≫ chunkInclusion C (hV (leOfHom g)) =
              chunkInclusion C (hV (leOfHom (f ≫ g))) := by
            rw [chunkInclusion, chunkInclusion, chunkInclusion, smallMap_comp, restrictFull_comp]
            have hidcomp : (EnrichedFunctor.id S (EnrichedFunctorCategory S C 𝒜)).comp S
                (EnrichedFunctor.id S (EnrichedFunctorCategory S C 𝒜)) =
                EnrichedFunctor.id S (EnrichedFunctorCategory S C 𝒜) :=
              EnrichedFunctor.ext S (fun _ ↦ rfl) (fun _ _ ↦ by simp)
            exact congrArg smallMap (restrictFull_congr hidcomp _ _)
          refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
          · rw [toEnrichedLocalization_chunkLocalizationInclusion_assoc,
              toEnrichedLocalization_chunkLocalizationInclusion,
              toEnrichedLocalization_chunkLocalizationInclusion, ← Category.assoc, hcomp]
          · rw [enrichedLocalizationCell_chunkLocalizationInclusion_assoc,
              enrichedLocalizationCell_chunkLocalizationInclusion,
              enrichedLocalizationCell_chunkLocalizationInclusion]
            congr 1
            refine Subtype.ext ?_
            dsimp only
            rw [Category.assoc, hcomp] }
    let c : Cocone D :=
      { pt := enrichedLocalization (liftLocalizationInterval.{w, v} J i) (largeFamily (𝒜 := 𝒜) J C)
        ι :=
          { app := fun p ↦ chunkLocalizedToLarge.{w, v} J i (V p) C
            naturality := fun p q g ↦ by
              dsimp only [D, Functor.const_obj_obj, Functor.const_obj_map]
              rw [Category.comp_id]
              exact chunkLocalizedToLarge_chunkInclusion J i C (hV (leOfHom g)) } }
    IsColimit c := by
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  intro D c
  -- Helper: any single object `x` of `J_!(𝒜_f^C)` lies in `V p` for some `p : P`.
  have hex_obj (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) :
      ∃ p : P, diagramsIn S C (V p) (largeOriginalObject J x).obj := by
    let img : ObjectProperty 𝒜 := ObjectProperty.ofObj (largeOriginalObject J x).obj.toEnrichedFunctor.obj
    have hsm : Small.{w} img.FullSubcategory := by
      refine small_of_surjective (f := fun c : C ↦ (⟨_, ⟨c⟩⟩ : img.FullSubcategory)) ?_
      rintro ⟨_, ⟨c⟩⟩
      exact ⟨c, rfl⟩
    obtain ⟨p, hp⟩ := hexhaust img hsm
    exact ⟨p, fun c ↦ hp _ ⟨c⟩⟩
  -- Witness of membership of `x` in `chunkToLarge J (V p) C`.
  let inChunk (p : P) (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj) :
      (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) :=
    ULift.up (equivShrink.{w} _ ⟨(largeOriginalObject J x).obj, hx, (largeOriginalObject J x).property.2⟩)
  have h_inChunk (p : P) (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj) :
      (chunkToLarge.{w, v} J (V p) C).obj (inChunk p x hx) = x := by
    dsimp only [chunkToLarge, inChunk]
    let X₀ : (fibrantPart (diagramsIn S C (V p))).FullSubcategory :=
      ⟨(largeOriginalObject J x).obj, hx, (largeOriginalObject J x).property.2⟩
    have h1 : (⟨(originalObject S _ (equivShrink.{w} _ X₀)).obj, fun _ ↦ trivial,
        (originalObject S _ (equivShrink.{w} _ X₀)).property.2⟩ :
        (allFibrantDiagrams (S := S) (𝒜 := 𝒜) C).FullSubcategory) = largeOriginalObject J x := by
      apply ObjectProperty.FullSubcategory.ext
      exact congrArg (ObjectProperty.FullSubcategory.obj (P := fibrantPart (diagramsIn S C (V p))))
        ((equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply X₀)
    rw [h1, toLargeFibrantObject_largeOriginalObject]
  have h_inChunk_le {p q : P} (hle : p ≤ q) (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj) :
      ((changeBaseLift.{w, v} J).map (chunkInclusion C (hV hle))).obj (inChunk p x hx) =
        inChunk q x (fun c ↦ hV hle _ (hx c)) := by
    apply congrArg ULift.up
    apply (equivShrink.{w} _).symm.injective
    apply ObjectProperty.FullSubcategory.ext
    dsimp only [inChunk, changeBaseLift, chunkInclusion, smallMap, restrictFull, originalObject,
      EnrichedFunctor.id]
    simp only [Equiv.symm_apply_apply]
  -- Helper: any pair `x, y` lies in a common `V p`.
  have hex_pair (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) :
      ∃ p : P, diagramsIn S C (V p) (largeOriginalObject J x).obj ∧
        diagramsIn S C (V p) (largeOriginalObject J y).obj := by
    obtain ⟨px, hpx⟩ := hex_obj x
    obtain ⟨py, hpy⟩ := hex_obj y
    obtain ⟨r, hxr, hyr⟩ := hdir px py
    exact ⟨r, fun c ↦ hV hxr _ (hpx c), fun c ↦ hV hyr _ (hpy c)⟩
  -- For any cocone `s`, extract the underlying enriched functor `f_p : J_!((V p)_f^C) ⟶ s.pt`.
  let baseF (s : Cocone D) (p : P) :
      (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) ⟶ s.pt :=
    (changeBaseLift.{w, v} J).map (toEnrichedLocalization i (chunkFamily (V p) C)) ≫ s.ι.app p
  have baseF_le (s : Cocone D) {p q : P} (hle : p ≤ q) :
      (changeBaseLift.{w, v} J).map (chunkInclusion C (hV hle)) ≫ baseF s q = baseF s p := by
    dsimp only [baseF]
    rw [← Functor.map_comp_assoc, ← toEnrichedLocalization_chunkLocalizationInclusion,
      Functor.map_comp_assoc]
    exact congrArg (_ ≫ ·) (s.w (homOfLE hle))
  -- Independence of `p` on objects.
  have baseF_obj_eq (s : Cocone D) {p q : P} (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hp : diagramsIn S C (V p) (largeOriginalObject J x).obj)
      (hq : diagramsIn S C (V q) (largeOriginalObject J x).obj) :
      (baseF s p).obj (inChunk p x hp) = (baseF s q).obj (inChunk q x hq) := by
    obtain ⟨r, hpr, hqr⟩ := hdir p q
    have h1 := congrArg (fun H : _ ⟶ s.pt ↦ H.obj (inChunk p x hp)) (baseF_le s hpr)
    have h2 := congrArg (fun H : _ ⟶ s.pt ↦ H.obj (inChunk q x hq)) (baseF_le s hqr)
    change (baseF s r).obj (((changeBaseLift.{w, v} J).map (chunkInclusion C (hV hpr))).obj
      (inChunk p x hp)) = (baseF s p).obj (inChunk p x hp) at h1
    change (baseF s r).obj (((changeBaseLift.{w, v} J).map (chunkInclusion C (hV hqr))).obj
      (inChunk q x hq)) = (baseF s q).obj (inChunk q x hq) at h2
    rw [h_inChunk_le hpr x hp] at h1
    rw [h_inChunk_le hqr x hq] at h2
    exact h1.symm.trans h2
  -- Object equality between `largeOriginalObject J x` and `originalObject S _ (inChunk p x hx).down`.
  have objEq (p : P) (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj) :
      (largeOriginalObject J x).obj = (originalObject S _ (inChunk p x hx).down).obj :=
    congrArg (ObjectProperty.FullSubcategory.obj (P := fibrantPart (diagramsIn S C (V p))))
      ((equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply
        ⟨(largeOriginalObject J x).obj, hx, (largeOriginalObject J x).property.2⟩).symm
  -- Hom identification between `J_!(𝒜_f^C)` and `J_!((V p)_f^C)` for `x, y ∈ V p`.
  let homIso (p : P) (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj)
      (hy : diagramsIn S C (V p) (largeOriginalObject J y).obj) :
      (x ⟶[S'] y) ⟶ (inChunk p x hx ⟶[S'] inChunk p y hy) :=
    J.map (eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
      (objEq p x hx) (objEq p y hy)))
  -- Independence of `p` on homs.
  have baseF_map_eq (s : Cocone D) {p q : P} (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
      (hx₁ : diagramsIn S C (V p) (largeOriginalObject J x).obj)
      (hy₁ : diagramsIn S C (V p) (largeOriginalObject J y).obj)
      (hx₂ : diagramsIn S C (V q) (largeOriginalObject J x).obj)
      (hy₂ : diagramsIn S C (V q) (largeOriginalObject J y).obj) :
      homIso p x y hx₁ hy₁ ≫ (baseF s p).map (inChunk p x hx₁) (inChunk p y hy₁) ≫
        eqToHom (congrArg₂ (fun a b : s.pt ↦ a ⟶[S'] b)
          (baseF_obj_eq s x hx₁ hx₂) (baseF_obj_eq s y hy₁ hy₂)) =
      homIso q x y hx₂ hy₂ ≫ (baseF s q).map (inChunk q x hx₂) (inChunk q y hy₂) := by
    obtain ⟨r, hpr, hqr⟩ := hdir p q
    have step : ∀ {a : P} (har : a ≤ r)
        (hxa : diagramsIn S C (V a) (largeOriginalObject J x).obj)
        (hya : diagramsIn S C (V a) (largeOriginalObject J y).obj),
        homIso a x y hxa hya ≫ (baseF s a).map (inChunk a x hxa) (inChunk a y hya) ≫
          eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w)
            (baseF_obj_eq s x hxa (fun c ↦ hV har _ (hxa c)))
            (baseF_obj_eq s y hya (fun c ↦ hV har _ (hya c)))) =
        homIso r x y (fun c ↦ hV har _ (hxa c)) (fun c ↦ hV har _ (hya c)) ≫
          (baseF s r).map (inChunk r x (fun c ↦ hV har _ (hxa c)))
            (inChunk r y (fun c ↦ hV har _ (hya c))) := by
      intro a har hxa hya
      have hm := FilteredEnrichedColimits.mapHom_comp (baseF_le s har)
        (a := inChunk a x hxa) (b := inChunk a y hya)
        (h_inChunk_le har x hxa) (h_inChunk_le har y hya)
        rfl rfl
        (baseF_obj_eq s x hxa (fun c ↦ hV har _ (hxa c)))
        (baseF_obj_eq s y hya (fun c ↦ hV har _ (hya c)))
      simp only [FilteredEnrichedColimits.mapHom_rfl] at hm
      change homIso a x y hxa hya ≫ FilteredEnrichedColimits.mapHom (baseF s a)
        (baseF_obj_eq s x hxa (fun c ↦ hV har _ (hxa c)))
        (baseF_obj_eq s y hya (fun c ↦ hV har _ (hya c))) = _
      rw [← hm, ← Category.assoc]
      congr 1
      change J.map _ ≫ J.map _ ≫ eqToHom _ = J.map _
      have hcomb : ∀ {u u' w w' : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V r)))}
          (hu : u = u') (hw : w = w'),
          eqToHom (congrArg₂ (fun m n : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V r))) ↦
            m ⟶[S'] n) hu hw) =
          J.map (eqToHom (congrArg₂ (fun m n : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V r))) ↦
            (originalObject S _ m.down).obj ⟶[S] (originalObject S _ n.down).obj) hu hw)) := by
        intro u u' w w' hu hw
        subst hu hw
        exact (J.map_id _).symm
      rw [hcomb (h_inChunk_le har x hxa) (h_inChunk_le har y hya), ← J.map_comp, ← J.map_comp]
      congr 1
      dsimp only [chunkInclusion, smallMap, restrictFull, EnrichedFunctor.id, transportHom]
      simp only [Category.assoc, eqToHom_trans]
      exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)
    have h1 := step hpr hx₁ hy₁
    have h2 := step hqr hx₂ hy₂
    have h3 : (baseF s q).map (inChunk q x hx₂) (inChunk q y hy₂) =
        ((baseF s q).map (inChunk q x hx₂) (inChunk q y hy₂) ≫
          eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w)
            (baseF_obj_eq s x hx₂ (fun c ↦ hV hqr _ (hx₂ c)))
            (baseF_obj_eq s y hy₂ (fun c ↦ hV hqr _ (hy₂ c))))) ≫
        eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w)
          (baseF_obj_eq s x hx₂ (fun c ↦ hV hqr _ (hx₂ c))).symm
          (baseF_obj_eq s y hy₂ (fun c ↦ hV hqr _ (hy₂ c))).symm) := by
      simp [eqToHom_trans]
    rw [h3, ← Category.assoc (homIso q x y hx₂ hy₂), h2, ← h1]
    simp [Category.assoc, eqToHom_trans]
  -- Build the induced enriched functor `descBase s : J_!(𝒜_f^C) ⟶ s.pt`.
  let descBase (s : Cocone D) : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C ⟶ s.pt := by
    let objF (x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) : s.pt :=
      (baseF s (hex_obj x).choose).obj (inChunk _ x (hex_obj x).choose_spec)
    let mapF (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C) :
        (x ⟶[S'] y) ⟶ (objF x ⟶[S'] objF y) :=
      let p := (hex_pair x y).choose
      let hp := (hex_pair x y).choose_spec
      homIso p x y hp.1 hp.2 ≫ (baseF s p).map (inChunk p x hp.1) (inChunk p y hp.2) ≫
        eqToHom (congrArg₂ (fun a b : s.pt ↦ a ⟶[S'] b)
          (baseF_obj_eq s x hp.1 (hex_obj x).choose_spec)
          (baseF_obj_eq s y hp.2 (hex_obj y).choose_spec))
    have hmapF_eq (p : P) (x y : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C)
        (hx : diagramsIn S C (V p) (largeOriginalObject J x).obj)
        (hy : diagramsIn S C (V p) (largeOriginalObject J y).obj) :
        mapF x y = homIso p x y hx hy ≫ (baseF s p).map (inChunk p x hx) (inChunk p y hy) ≫
          eqToHom (congrArg₂ (fun a b : s.pt ↦ a ⟶[S'] b)
            (baseF_obj_eq s x hx (hex_obj x).choose_spec)
            (baseF_obj_eq s y hy (hex_obj y).choose_spec)) := by
      dsimp only [mapF]
      have h := baseF_map_eq s x y (hex_pair x y).choose_spec.1 (hex_pair x y).choose_spec.2 hx hy
      rw [← Category.assoc, ← Category.assoc]
      have := congrArg (· ≫ eqToHom (congrArg₂ (fun a b : s.pt ↦ a ⟶[S'] b)
        (baseF_obj_eq s x hx (hex_obj x).choose_spec)
        (baseF_obj_eq s y hy (hex_obj y).choose_spec))) h
      simpa only [Category.assoc, eqToHom_trans] using this
    refine
      { obj := objF
        map := mapF
        map_id := fun x ↦ ?_
        map_comp := fun x y z ↦ ?_ }
    · let p := (hex_obj x).choose
      have hp := (hex_obj x).choose_spec
      rw [hmapF_eq p x x hp hp, eqToHom_refl, Category.comp_id]
      dsimp only [homIso]
      change (ε J ≫ J.map (eId S (largeOriginalObject J x).obj)) ≫
          J.map _ ≫ (baseF s p).map (inChunk p x hp) (inChunk p x hp) = _
      rw [Category.assoc, ← J.map_comp_assoc]
      have hid : eId S (largeOriginalObject J x).obj ≫
          eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
            (objEq p x hp) (objEq p x hp)) =
          eId S (originalObject S _ (inChunk p x hp).down).obj := by
        have haux : ∀ {A B : EnrichedFunctorCategory S C 𝒜} (h : A = B),
            eId S A ≫ eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b) h h) =
              eId S B := fun h ↦ by subst h; exact Category.comp_id _
        exact haux (objEq p x hp)
      rw [hid, ← Category.assoc]
      exact (baseF s p).map_id (inChunk p x hp)
    · obtain ⟨p₁, hx₁, hy₁⟩ := hex_pair x y
      obtain ⟨p₂, hz₂⟩ := hex_obj z
      obtain ⟨p, h1, h2⟩ := hdir p₁ p₂
      have hx : diagramsIn S C (V p) (largeOriginalObject J x).obj := fun c ↦ hV h1 _ (hx₁ c)
      have hy : diagramsIn S C (V p) (largeOriginalObject J y).obj := fun c ↦ hV h1 _ (hy₁ c)
      have hz : diagramsIn S C (V p) (largeOriginalObject J z).obj := fun c ↦ hV h2 _ (hz₂ c)
      rw [hmapF_eq p x z hx hz, hmapF_eq p x y hx hy, hmapF_eq p y z hy hz]
      dsimp only [homIso]
      change (μ J _ _ ≫ J.map (eComp S (largeOriginalObject J x).obj (largeOriginalObject J y).obj
          (largeOriginalObject J z).obj)) ≫ J.map _ ≫
          (baseF s p).map _ _ ≫ eqToHom _ =
        ((J.map _ ≫ (baseF s p).map _ _ ≫ eqToHom _) ⊗ₘ
          (J.map _ ≫ (baseF s p).map _ _ ≫ eqToHom _)) ≫ eComp S' _ _ _
      rw [Category.assoc, ← J.map_comp_assoc]
      have hcomp_s : eComp S (largeOriginalObject J x).obj (largeOriginalObject J y).obj
          (largeOriginalObject J z).obj ≫
          eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
            (objEq p x hx) (objEq p z hz)) =
          (eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
            (objEq p x hx) (objEq p y hy)) ⊗ₘ
          eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
            (objEq p y hy) (objEq p z hz))) ≫
          eComp S (originalObject S _ (inChunk p x hx).down).obj
            (originalObject S _ (inChunk p y hy).down).obj
            (originalObject S _ (inChunk p z hz).down).obj := by
        have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : EnrichedFunctorCategory S C 𝒜}
            (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂),
            eComp S A₁ B₁ C₁ ≫
              eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b) hA hC) =
            (eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b) hA hB) ⊗ₘ
              eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b) hB hC)) ≫
            eComp S A₂ B₂ C₂ := fun hA hB hC ↦ by subst hA hB hC; simp
        exact haux (objEq p x hx) (objEq p y hy) (objEq p z hz)
      rw [hcomp_s, J.map_comp, Category.assoc, ← μ_natural_assoc]
      have hmc := (baseF s p).map_comp (inChunk p x hx) (inChunk p y hy) (inChunk p z hz)
      change (μ J ((originalObject S _ (inChunk p x hx).down).obj ⟶[S]
          (originalObject S _ (inChunk p y hy).down).obj)
          ((originalObject S _ (inChunk p y hy).down).obj ⟶[S]
          (originalObject S _ (inChunk p z hz).down).obj) ≫
        J.map (eComp S (originalObject S _ (inChunk p x hx).down).obj
          (originalObject S _ (inChunk p y hy).down).obj
          (originalObject S _ (inChunk p z hz).down).obj)) ≫
        (baseF s p).map (inChunk p x hx) (inChunk p z hz) =
        ((baseF s p).map (inChunk p x hx) (inChunk p y hy) ⊗ₘ
          (baseF s p).map (inChunk p y hy) (inChunk p z hz)) ≫ eComp S' _ _ _ at hmc
      rw [Category.assoc] at hmc
      rw [reassoc_of% hmc]
      have htrans : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : s.pt} (ha : a₁ = a₂) (hb : b₁ = b₂) (hc : c₁ = c₂),
          eComp S' a₁ b₁ c₁ ≫ eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w) ha hc) =
            (eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w) ha hb) ⊗ₘ
              eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w) hb hc)) ≫ eComp S' a₂ b₂ c₂ := by
        intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
        subst ha hb hc
        simp
      rw [htrans (baseF_obj_eq s x hx (hex_obj x).choose_spec)
        (baseF_obj_eq s y hy (hex_obj y).choose_spec)
        (baseF_obj_eq s z hz (hex_obj z).choose_spec),
        ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc]
  -- Check that `chunkToLarge J (V p) C ≫ descBase s = baseF s p`.
  have hdescBase_comp (s : Cocone D) (p : P) :
      chunkToLarge.{w, v} J (V p) C ≫ descBase s = baseF s p := by
    have hobj : ∀ a : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))),
        (descBase s).obj ((chunkToLarge.{w, v} J (V p) C).obj a) = (baseF s p).obj a := fun a ↦ by
      let x := (chunkToLarge.{w, v} J (V p) C).obj a
      have hx : diagramsIn S C (V p) (largeOriginalObject J x).obj := by
        dsimp only [x, chunkToLarge]
        rw [largeOriginalObject_toLargeFibrantObject]
        exact (originalObject S _ a.down).property.1
      have ha : inChunk p x hx = a := by
        rcases a with ⟨a⟩
        apply congrArg ULift.up
        apply (equivShrink.{w} _).symm.injective
        apply ObjectProperty.FullSubcategory.ext
        dsimp only [inChunk, x, chunkToLarge]
        rw [(equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply]
        change (largeOriginalObject J (toLargeFibrantObject J _)).obj = _
        rw [largeOriginalObject_toLargeFibrantObject]
      exact (baseF_obj_eq s x (hex_obj x).choose_spec hx).trans (congrArg (baseF s p).obj ha)
    refine EnrichedFunctor.ext S' hobj (fun a b ↦ ?_)
    let x := (chunkToLarge.{w, v} J (V p) C).obj a
    let y := (chunkToLarge.{w, v} J (V p) C).obj b
    have hx : diagramsIn S C (V p) (largeOriginalObject J x).obj := by
      dsimp only [x, chunkToLarge]
      rw [largeOriginalObject_toLargeFibrantObject]
      exact (originalObject S _ a.down).property.1
    have hy : diagramsIn S C (V p) (largeOriginalObject J y).obj := by
      dsimp only [y, chunkToLarge]
      rw [largeOriginalObject_toLargeFibrantObject]
      exact (originalObject S _ b.down).property.1
    have ha : inChunk p x hx = a := by
      rcases a with ⟨a⟩
      apply congrArg ULift.up
      apply (equivShrink.{w} _).symm.injective
      apply ObjectProperty.FullSubcategory.ext
      dsimp only [inChunk, x, chunkToLarge]
      rw [(equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply]
      change (largeOriginalObject J (toLargeFibrantObject J _)).obj = _
      rw [largeOriginalObject_toLargeFibrantObject]
    have hb : inChunk p y hy = b := by
      rcases b with ⟨b⟩
      apply congrArg ULift.up
      apply (equivShrink.{w} _).symm.injective
      apply ObjectProperty.FullSubcategory.ext
      dsimp only [inChunk, y, chunkToLarge]
      rw [(equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply]
      change (largeOriginalObject J (toLargeFibrantObject J _)).obj = _
      rw [largeOriginalObject_toLargeFibrantObject]
    change ((chunkToLarge.{w, v} J (V p) C).map a b ≫ (descBase s).map x y) ≫ eqToHom _ = (baseF s p).map a b
    rw [Category.assoc]
    have hmap : (descBase s).map x y = homIso p x y hx hy ≫
        (baseF s p).map (inChunk p x hx) (inChunk p y hy) ≫
        eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w)
          (baseF_obj_eq s x hx (hex_obj x).choose_spec)
          (baseF_obj_eq s y hy (hex_obj y).choose_spec)) := by
      dsimp only [descBase]
      have h := baseF_map_eq s x y (hex_pair x y).choose_spec.1 (hex_pair x y).choose_spec.2 hx hy
      have := congrArg (· ≫ eqToHom (congrArg₂ (fun u w : s.pt ↦ u ⟶[S'] w)
        (baseF_obj_eq s x hx (hex_obj x).choose_spec)
        (baseF_obj_eq s y hy (hex_obj y).choose_spec))) h
      simpa only [Category.assoc, eqToHom_trans] using this
    rw [hmap, Category.assoc, Category.assoc, eqToHom_trans]
    have hcomp1 : (chunkToLarge.{w, v} J (V p) C).map a b ≫ homIso p x y hx hy =
        eqToHom (congrArg₂ (fun u w : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) ↦
          u ⟶[S'] w) ha.symm hb.symm) := by
      change J.map _ ≫ J.map _ = _
      have hcomb : ∀ {u₁ u₂ v₁ v₂ : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p)))}
          (hu : u₁ = u₂) (hv : v₁ = v₂),
          eqToHom (congrArg₂ (fun m n : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) ↦
            m ⟶[S'] n) hu hv) =
          J.map (eqToHom (congrArg₂ (fun m n : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) ↦
            (originalObject S _ m.down).obj ⟶[S] (originalObject S _ n.down).obj) hu hv)) := by
        intro u₁ u₂ v₁ v₂ hu hv
        subst hu hv
        exact (J.map_id _).symm
      rw [hcomb ha.symm hb.symm, ← J.map_comp, eqToHom_trans]
    rw [← Category.assoc, hcomp1]
    have hcast : ∀ {u₁ u₂ v₁ v₂ : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p)))}
        (hu : u₁ = u₂) (hv : v₁ = v₂),
        eqToHom (congrArg₂ (fun m n : (changeBaseLift.{w, v} J).obj (fibrantChunk S (diagramsIn S C (V p))) ↦
          m ⟶[S'] n) hu hv) ≫
          (baseF s p).map u₂ v₂ ≫
          eqToHom (congrArg₂ (fun m n : s.pt ↦ m ⟶[S'] n)
            (congrArg (baseF s p).obj hu.symm) (congrArg (baseF s p).obj hv.symm)) =
          (baseF s p).map u₁ v₁ := by
      intro u₁ u₂ v₁ v₂ hu hv
      subst hu hv
      simp
    exact hcast ha.symm hb.symm
  -- For each `w : LargeWeakEquivalence J C` and `p` containing `w.1, w.2.1`, build the
  -- corresponding `chunkWeakEquivalences` element in `V p`.
  let mkChunkWE (p : P) (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J w.1).obj)
      (hy : diagramsIn S C (V p) (largeOriginalObject J w.2.1).obj) :
      chunkWeakEquivalences S (diagramsIn S C (V p)) := by
    let φ : walkingArrow (𝟙_ S) ⟶ fibrantChunk S (diagramsIn S C (V p)) :=
      WalkingArrow.desc (𝟙_ S) (inChunk p w.1 hx).down (inChunk p w.2.1 hy).down
        (eHomEquiv S w.2.2.down.1 ≫
          eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b)
            (objEq p w.1 hx) (objEq p w.2.1 hy)))
    have hφ : weakEquivalences (EnrichedFunctorCategory S C 𝒜) (smallModelArrow φ) := by
      have haux : ∀ {A B A' B' : EnrichedFunctorCategory S C 𝒜} (hA : A = A') (hB : B = B')
          (f : A ⟶ B), weakEquivalences (EnrichedFunctorCategory S C 𝒜) f →
          weakEquivalences (EnrichedFunctorCategory S C 𝒜)
            ((eHomEquiv S (C := EnrichedFunctorCategory S C 𝒜)).symm
              (eHomEquiv S f ≫ eqToHom (congrArg₂ (fun a b : EnrichedFunctorCategory S C 𝒜 ↦ a ⟶[S] b) hA hB))) := by
        intro A B A' B' hA hB f hf
        subst hA hB
        simpa only [eqToHom_refl, Category.comp_id, Equiv.symm_apply_apply] using hf
      exact haux (objEq p w.1 hx) (objEq p w.2.1 hy) w.2.2.down.1 w.2.2.down.2
    exact ⟨φ, hφ⟩
  have h_mkChunkWE_le {p q : P} (hle : p ≤ q) (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J w.1).obj)
      (hy : diagramsIn S C (V p) (largeOriginalObject J w.2.1).obj) :
      (⟨(mkChunkWE p w hx hy).1 ≫ chunkInclusion C (hV hle),
        chunkInclusion_weakEquivalence (hV hle) (mkChunkWE p w hx hy)⟩ :
        chunkWeakEquivalences S (diagramsIn S C (V q))) =
        mkChunkWE q w (fun c ↦ hV hle _ (hx c)) (fun c ↦ hV hle _ (hy c)) := by
    apply Subtype.ext
    refine WalkingArrow.ext (𝟙_ S) ?_ ?_ ?_
    · exact congrArg ULift.down (h_inChunk_le hle w.1 hx)
    · exact congrArg ULift.down (h_inChunk_le hle w.2.1 hy)
    · change ((eHomEquiv S w.2.2.down.1 ≫ eqToHom _) ≫ 𝟙 _ ≫ eqToHom _) ≫ eqToHom _ =
        eHomEquiv S w.2.2.down.1 ≫ eqToHom _
      simp [Category.assoc, eqToHom_trans]
  have h_mkChunkWE_toLarge (p : P) (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C)
      (hx : diagramsIn S C (V p) (largeOriginalObject J w.1).obj)
      (hy : diagramsIn S C (V p) (largeOriginalObject J w.2.1).obj) :
      chunkWeakEquivalenceToLarge.{w, v} J (V p) C (mkChunkWE p w hx hy) = w := by
    refine largeWeakEquivalence_eq J (h_inChunk p w.1 hx) (h_inChunk p w.2.1 hy) ?_
    dsimp only [chunkWeakEquivalenceToLarge, mkChunkWE, WalkingArrow.desc]
    simp only [Equiv.apply_symm_apply, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  have h_mkChunkWE_of_chunk (p : P) (x : chunkWeakEquivalences S (diagramsIn S C (V p))) :
      ∃ (hx : diagramsIn S C (V p) (largeOriginalObject J (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).1).obj)
        (hy : diagramsIn S C (V p) (largeOriginalObject J (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).2.1).obj),
        mkChunkWE p (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x) hx hy = x := by
    have hx : diagramsIn S C (V p) (largeOriginalObject J (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).1).obj := by
      dsimp only [chunkWeakEquivalenceToLarge, chunkToLarge]
      rw [largeOriginalObject_toLargeFibrantObject]
      exact (originalObject S _ (x.1.obj WalkingArrow.Obj.source)).property.1
    have hy : diagramsIn S C (V p) (largeOriginalObject J (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).2.1).obj := by
      dsimp only [chunkWeakEquivalenceToLarge, chunkToLarge]
      rw [largeOriginalObject_toLargeFibrantObject]
      exact (originalObject S _ (x.1.obj WalkingArrow.Obj.target)).property.1
    refine ⟨hx, hy, Subtype.ext ?_⟩
    have hs : (inChunk p (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).1 hx).down =
        x.1.obj WalkingArrow.Obj.source := by
      apply (equivShrink.{w} _).symm.injective
      apply ObjectProperty.FullSubcategory.ext
      dsimp only [inChunk, chunkWeakEquivalenceToLarge, chunkToLarge]
      rw [(equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply]
      change (largeOriginalObject J (toLargeFibrantObject J _)).obj = _
      rw [largeOriginalObject_toLargeFibrantObject]
    have ht : (inChunk p (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x).2.1 hy).down =
        x.1.obj WalkingArrow.Obj.target := by
      apply (equivShrink.{w} _).symm.injective
      apply ObjectProperty.FullSubcategory.ext
      dsimp only [inChunk, chunkWeakEquivalenceToLarge, chunkToLarge]
      rw [(equivShrink.{w} (fibrantPart (diagramsIn S C (V p))).FullSubcategory).symm_apply_apply]
      change (largeOriginalObject J (toLargeFibrantObject J _)).obj = _
      rw [largeOriginalObject_toLargeFibrantObject]
    refine WalkingArrow.ext (𝟙_ S) hs ht ?_
    dsimp only [mkChunkWE, chunkWeakEquivalenceToLarge, WalkingArrow.desc]
    simp only [Equiv.apply_symm_apply, Category.assoc,
      eqToHom_trans, eqToHom_refl, Category.comp_id]
  -- Independence of `p` on localization cells.
  have cell_eq (s : Cocone D) {p q : P} (w : LargeWeakEquivalence.{w, v} (𝒜 := 𝒜) J C)
      (hx₁ : diagramsIn S C (V p) (largeOriginalObject J w.1).obj)
      (hy₁ : diagramsIn S C (V p) (largeOriginalObject J w.2.1).obj)
      (hx₂ : diagramsIn S C (V q) (largeOriginalObject J w.1).obj)
      (hy₂ : diagramsIn S C (V q) (largeOriginalObject J w.2.1).obj) :
      (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V p) C)
          (mkChunkWE p w hx₁ hy₁)) ≫ s.ι.app p =
      (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V q) C)
          (mkChunkWE q w hx₂ hy₂)) ≫ s.ι.app q := by
    obtain ⟨r, hpr, hqr⟩ := hdir p q
    have step : ∀ {a : P} (har : a ≤ r)
        (hxa : diagramsIn S C (V a) (largeOriginalObject J w.1).obj)
        (hya : diagramsIn S C (V a) (largeOriginalObject J w.2.1).obj),
        (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V a) C)
            (mkChunkWE a w hxa hya)) ≫ s.ι.app a =
        (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V r) C)
            (mkChunkWE r w (fun c ↦ hV har _ (hxa c)) (fun c ↦ hV har _ (hya c)))) ≫ s.ι.app r := by
      intro a har hxa hya
      rw [← s.w (homOfLE har)]
      change (changeBaseLift.{w, v} J).map _ ≫
        (changeBaseLift.{w, v} J).map (chunkLocalizationInclusion i C (hV har)) ≫ s.ι.app r = _
      rw [← Functor.map_comp_assoc, enrichedLocalizationCell_chunkLocalizationInclusion,
        h_mkChunkWE_le har w hxa hya]
    exact (step hpr hx₁ hy₁).trans (step hqr hx₂ hy₂).symm
  -- Assemble the `IsColimit c` proof!
  let descFn (s : Cocone D) :
      enrichedLocalization (liftLocalizationInterval.{w, v} J i) (largeFamily J C) ⟶ s.pt :=
    enrichedLocalizationDesc (descBase s)
      (fun w ↦
        let p := (hex_pair w.1 w.2.1).choose
        let hp := (hex_pair w.1 w.2.1).choose_spec
        (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V p) C)
          (mkChunkWE p w hp.1 hp.2)) ≫ s.ι.app p)
      (fun w ↦ by
        let p := (hex_pair w.1 w.2.1).choose
        let hp := (hex_pair w.1 w.2.1).choose_spec
        dsimp only [liftLocalizationInterval]
        rw [Category.assoc, ← Functor.map_comp_assoc, enrichedLocalizationCell_condition,
          Functor.map_comp_assoc]
        change (walkingArrowUnitIso J).hom ≫
          (changeBaseLift.{w, v} J).map (chunkFamily (V p) C (mkChunkWE p w hp.1 hp.2)) ≫
            baseF s p = largeFamily J C w ≫ descBase s
        rw [← hdescBase_comp s p, ← Category.assoc, ← Category.assoc]
        have hf := chunkToLarge_family J (V p) C (mkChunkWE p w hp.1 hp.2)
        dsimp only [liftLocalizationFamily] at hf
        rw [hf, h_mkChunkWE_toLarge p w hp.1 hp.2])
  refine
    { desc := descFn
      fac := fun s p ↦ ?_
      uniq := fun s m hm ↦ ?_ }
  · apply (cancel_epi (changeBaseLift_enrichedLocalizationIso.{w, v} J i (chunkFamily (V p) C)).inv).1
    refine enrichedLocalization_hom_ext ?_ (fun x ↦ ?_)
    · rw [toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc,
        toEnrichedLocalization_changeBaseLift_enrichedLocalizationIso_inv_assoc]
      change (changeBaseLift.{w, v} J).map (toEnrichedLocalization i (chunkFamily (V p) C)) ≫
          chunkLocalizedToLarge.{w, v} J i (V p) C ≫ descFn s = baseF s p
      rw [toEnrichedLocalization_chunkLocalizedToLarge_assoc]
      dsimp only [descFn]
      rw [toEnrichedLocalization_desc, hdescBase_comp s p]
    · rw [enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc,
        enrichedLocalizationCell_changeBaseLift_enrichedLocalizationIso_inv_assoc]
      change (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V p) C) x.down) ≫
          chunkLocalizedToLarge.{w, v} J i (V p) C ≫ descFn s =
        (changeBaseLift.{w, v} J).map (enrichedLocalizationCell i (chunkFamily (V p) C) x.down) ≫
          s.ι.app p
      rw [enrichedLocalizationCell_chunkLocalizedToLarge_assoc]
      dsimp only [descFn]
      rw [enrichedLocalizationCell_desc]
      obtain ⟨hx, hy, hmk⟩ := h_mkChunkWE_of_chunk p x.down
      rw [cell_eq s (chunkWeakEquivalenceToLarge.{w, v} J (V p) C x.down)
        (hex_pair _ _).choose_spec.1 (hex_pair _ _).choose_spec.2 hx hy, hmk]
  · refine enrichedLocalization_hom_ext ?_ (fun w ↦ ?_)
    · dsimp only [descFn]
      rw [toEnrichedLocalization_desc]
      have hcomp (p : P) :
          chunkToLarge.{w, v} J (V p) C ≫
            (toEnrichedLocalization _ (largeFamily J C) ≫ m) = baseF s p := by
        rw [← Category.assoc, ← toEnrichedLocalization_chunkLocalizedToLarge, Category.assoc]
        exact congrArg (_ ≫ ·) (hm p)
      have hobj : ∀ x : largeFibrantDiagram.{w, v} (𝒜 := 𝒜) J C,
          (toEnrichedLocalization _ (largeFamily J C) ≫ m).obj x = (descBase s).obj x := fun x ↦ by
        let p := (hex_obj x).choose
        have hp := (hex_obj x).choose_spec
        have h1 := congrArg (fun H : _ ⟶ s.pt ↦ H.obj (inChunk p x hp)) (hcomp p)
        change (toEnrichedLocalization _ (largeFamily J C) ≫ m).obj
          ((chunkToLarge.{w, v} J (V p) C).obj (inChunk p x hp)) = (baseF s p).obj (inChunk p x hp) at h1
        rw [h_inChunk p x hp] at h1
        exact h1
      refine EnrichedFunctor.ext S' hobj (fun x y ↦ ?_)
      let p := (hex_pair x y).choose
      have hp := (hex_pair x y).choose_spec
      have h1 := FilteredEnrichedColimits.mapHom_comp (hcomp p)
        (a := inChunk p x hp.1) (b := inChunk p y hp.2)
        (h_inChunk p x hp.1) (h_inChunk p y hp.2)
        (hobj x) (hobj y)
        (baseF_obj_eq s x hp.1 (hex_obj x).choose_spec)
        (baseF_obj_eq s y hp.2 (hex_obj y).choose_spec)
      have hmap : (descBase s).map x y = homIso p x y hp.1 hp.2 ≫
          FilteredEnrichedColimits.mapHom (baseF s p)
            (baseF_obj_eq s x hp.1 (hex_obj x).choose_spec)
            (baseF_obj_eq s y hp.2 (hex_obj y).choose_spec) := rfl
      rw [hmap, ← h1]
      have hcancel : homIso p x y hp.1 hp.2 ≫
          FilteredEnrichedColimits.mapHom (chunkToLarge.{w, v} J (V p) C)
            (h_inChunk p x hp.1) (h_inChunk p y hp.2) = 𝟙 (x ⟶[S'] y) := by
        change J.map _ ≫ J.map _ ≫ eqToHom _ = 𝟙 _
        rw [eqToHom_largeFibrant J (h_inChunk p x hp.1) (h_inChunk p y hp.2),
          ← J.map_comp, ← J.map_comp, eqToHom_trans, eqToHom_trans, eqToHom_refl, J.map_id]
      rw [← Category.assoc, hcancel, Category.id_comp]
      rfl
    · dsimp only [descFn]
      rw [enrichedLocalizationCell_desc]
      let p := (hex_pair w.1 w.2.1).choose
      have hp := (hex_pair w.1 w.2.1).choose_spec
      rw [← hm p]
      change _ = (changeBaseLift.{w, v} J).map _ ≫
        chunkLocalizedToLarge.{w, v} J i (V p) C ≫ m
      rw [enrichedLocalizationCell_chunkLocalizedToLarge_assoc,
        h_mkChunkWE_toLarge p w hp.1 hp.2]

end ExactColimit

/-! ### General universe-enlarged HTT Corollary A.3.6.18 -/

section LargeCorollary

variable {S : Type u} {S' : Type u'} [Category.{w} S] [Category.{max w v} S']
  [CartesianMonoidalCategory S] [SymmetricCategory S]
  [ModelCategory S] [IsMonoidalModelCategory S]
  [HasLimitsOfSize.{w, w} S] [HasLimitsOfSize.{0, 0} S]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorLeft X)]
  [∀ X : S, PreservesColimit (Functor.empty.{0} S) (tensorRight X)]
  [(weakEquivalences S).IsMonoidal] [MonoidalClosed S]
  [CartesianMonoidalCategory S'] [SymmetricCategory S']
  [ModelCategory S']
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorLeft X)]
  [∀ X : S', PreservesColimit (Functor.empty.{0} S') (tensorRight X)]
  [(weakEquivalences S').IsMonoidal]

omit [SymmetricCategory S'] [ModelCategory S'] [(weakEquivalences S').IsMonoidal] in
/-- The cofinal chunk argument for the literal localized diagram uses the model on
the enlarged category of enriched categories through the two top-cone comparisons. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit_of_model
    (hS : IsExcellentModelCategory S)
    [HasInitial S'] [ModelCategory (EnrichedCat.{max w v, u', max w v} S')]
    [HasColimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} S')]
    [HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S')]
    (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C))
    (hlift :
      letI := hS.enrichedModel
      letI := hS.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
      ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S),
        IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J)))
    (hstab :
      ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
        letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
          (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S') (c : Cocone Z),
          IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
            IsHomotopyLimit (topCone c.pt)) :
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP
      (liftLocalizationInterval.{w, v} J i))) := by
  have : IsLocallyPresentable.{w} S := hS.isLocallyPresentable
  have : HasColimitsOfSize.{w, w} S := inferInstance
  have : ∀ X : S, PreservesColimitsOfSize.{w, w} (tensorLeft X) := hS.preservesColimits_tensorLeft
  have : ∀ X : S, PreservesColimitsOfSize.{w, w} (tensorRight X) := hS.preservesColimits_tensorRight
  have : HasColimitsOfSize.{w, w} (EnrichedCat.{w, u, w} S) := hS.hasColimitsOfSize_enrichedCat
  have : HasPushouts (EnrichedCat.{w, u, w} S) := inferInstance
  have : HasPushouts (EnrichedCat.{max w v, u', max w v} S') := inferInstance
  have : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
  -- Step 1: Obtain `κ₀` and cofinal `𝒦` from unconditional chunk limits.
  obtain ⟨κ₀, 𝒦, hcofinal, -, hlim, hκ₀⟩ :=
    hS.localizedChunkLimits_unconditional 𝒜 hA hAe C hP i e he hi hwe hb
  obtain ⟨κ_stab, hstab'⟩ := hstab
  -- Pick a regular `κ : Cardinal.{w}` dominating both `κ₀` and `κ_stab`.
  let κ : Cardinal.{w} := Order.succ (max (max κ₀ κ_stab) Cardinal.aleph0)
  have : Fact κ.IsRegular := ⟨Cardinal.isRegular_succ (le_max_right _ _)⟩
  have : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
  have hκ₀_le : κ₀ ≤ κ := (le_max_left _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have hκs_le : κ_stab ≤ κ := (le_max_right _ _).trans ((le_max_left _ _).trans (Order.le_succ _))
  have : IsCardinalFiltered 𝒦.FullSubcategory κ := (hκ₀ κ hκ₀_le).1
  -- Step 2: Shrink `𝒦.FullSubcategory` to a `max w v`-small preorder `P`.
  have : Small.{max w v} (ObjectProperty 𝒜) := small_objectProperty.{w, v}
  have : Small.{max w v} (IndexChunk 𝒜 C) :=
    small_of_injective (f := Subtype.val) Subtype.val_injective
  have : Small.{max w v} 𝒦.FullSubcategory :=
    small_of_injective (f := ObjectProperty.FullSubcategory.obj)
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  let P := Shrink.{max w v} 𝒦.FullSubcategory
  let eP : P ≃ 𝒦.FullSubcategory := (equivShrink.{max w v} 𝒦.FullSubcategory).symm
  let : Preorder P := Preorder.lift (fun p : P ↦ (eP p).obj)
  let eqCat : P ≌ 𝒦.FullSubcategory :=
    { functor :=
        { obj := eP
          map := fun {p q} f ↦ ObjectProperty.homMk (homOfLE (leOfHom (X := P) f)) }
      inverse :=
        { obj := eP.symm
          map := fun {U V} f ↦ homOfLE (by
            change (eP (eP.symm U)).obj ≤ (eP (eP.symm V)).obj
            simpa only [Equiv.apply_symm_apply] using leOfHom f.hom) }
      unitIso := NatIso.ofComponents (fun p ↦ eqToIso (eP.symm_apply_apply p).symm)
        (fun _ ↦ Subsingleton.elim _ _)
      counitIso := NatIso.ofComponents (fun U ↦ eqToIso (eP.apply_symm_apply U))
        (fun _ ↦ by ext; exact Subsingleton.elim _ _) }
  have : IsCardinalFiltered P (Cardinal.lift.{v, w} κ) :=
    isCardinalFiltered_of_equivalence_lift eqCat κ
  -- Step 3: Build the diagram `Z : P ⥤ Aᵒᵖ ⥤ Cat_{S'}` and the exact colimit cocone to
  -- `largeLocalizedDiagram`.
  let V : P → ObjectProperty 𝒜 := fun p ↦ (eP p).obj.1
  have hV : Monotone V := fun _ _ h ↦ h
  have (p : P) : Small.{w} (V p).FullSubcategory :=
    have : ObjectProperty.Small.{w} (V p) := (eP p).obj.2.1
    inferInstance
  let Z : P ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S' :=
    chunkLocalizationFunctor hAe i C hP V hV ⋙
      (Functor.whiskeringRight Aᵒᵖ _ _).obj (changeBaseLift.{w, v} J)
  let cZ : Cocone Z :=
    { pt := largeLocalizedDiagram.{w, v} J hAe C hP (liftLocalizationInterval.{w, v} J i)
      ι :=
        { app := fun p ↦
            { app := fun a ↦ chunkLocalizedToLarge.{w, v} J i (V p) (C.obj a.unop)
              naturality := fun _ _ f ↦ chunkLocalizedToLarge_naturality J hAe i (V p) C hP f }
          naturality := fun p q g ↦ by
            ext a : 2
            dsimp only [Z, Functor.comp_obj, Functor.comp_map, Functor.whiskeringRight_obj_obj,
              Functor.whiskeringRight_obj_map, Functor.const_obj_obj, Functor.const_obj_map,
              NatTrans.comp_app, NatTrans.id_app, Functor.whiskerRight_app]
            rw [Category.comp_id]
            exact chunkLocalizedToLarge_chunkInclusion J i (C.obj a.unop) (hV (leOfHom g)) } }
  have hdir (p q : P) : ∃ r : P, p ≤ r ∧ q ≤ r := by
    have : CategoryTheory.IsFiltered 𝒦.FullSubcategory := isFiltered_of_isCardinalFiltered _ κ
    obtain ⟨W, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs (eP p) (eP q)
    refine ⟨eP.symm W, ?_, ?_⟩
    · change (eP p).obj ≤ (eP (eP.symm W)).obj
      simpa only [Equiv.apply_symm_apply] using leOfHom f.hom
    · change (eP q).obj ≤ (eP (eP.symm W)).obj
      simpa only [Equiv.apply_symm_apply] using leOfHom g.hom
  have hexhaust (U : ObjectProperty 𝒜) (hU : Small.{w} U.FullSubcategory) :
      ∃ p : P, U ≤ V p := by
    have hsmSub : Small.{w} (Subtype U) :=
      small_of_injective (f := fun x : Subtype U ↦ (⟨x.1, x.2⟩ : U.FullSubcategory))
        (fun _ _ h ↦ Subtype.ext (congrArg ObjectProperty.FullSubcategory.obj h))
    have : ObjectProperty.Small.{w} U := ⟨hsmSub.equiv_small⟩
    obtain ⟨W, hUW⟩ := SimultaneousChunk.exists_le hS hA hAe
      (C := fun a : A ↦ (C.obj a : Type w)) hP U
    obtain ⟨W', hW'K, hWW'⟩ := hcofinal ⟨W.1, W.2.1, W.2.2.1, W.2.2.2⟩
    refine ⟨eP.symm ⟨W', hW'K⟩, hUW.trans (hWW'.trans ?_)⟩
    change W'.1 ≤ (eP (eP.symm ⟨W', hW'K⟩)).obj.1
    rw [Equiv.apply_symm_apply]
  have hcZ : IsColimit cZ := by
    refine evaluationJointlyReflectsColimits _ fun a ↦ ?_
    exact isColimit_largeLocalizedDiagram_pointwise.{w, v} J i (C.obj a.unop) V hV hdir hexhaust
  -- Step 4: Apply `hlift` at each `p : P` and pass to the `Cardinal.lift κ`-filtered colimit.
  exact hstab' κ hκs_le P Z cZ hcZ fun p ↦ hlift _ (hlim (eP p).obj (eP p).property)

/-- **Universe-enlarged printed HTT Corollary A.3.6.18** (printed p. 905; Hub `#3707`).

Let `S` be an excellent Cartesian model category, `𝒜` a combinatorial `S`-enriched model category,
`A` a small partially ordered set with a largest element `⊤`, and `C : A ⥤ Cat_S` a diagram of
small `S`-enriched categories (not assumed cofibrant) exhibiting `C(⊤)` as a homotopy colimit of
`{C(a)}_{a < ⊤}`.

Let `(S', J : S ⥤ S')` be a universe enlargement into an excellent Cartesian model category `S'`
in universe `max w v` with `Small.{max w v} 𝒜` such that:
1. `J` is strong monoidal and preserves `w`-small colimits;
2. `changeBaseLift J : Cat_S ⥤ Cat_{S'}` preserves `w`-small homotopy limit cones at `⊤` in
   `Aᵒᵖ ⥤ Cat_S`;
3. there exists a **`w`-small** regular cardinal `κ_stab : Cardinal.{w}` such that homotopy limit
   cones at `⊤` in `Aᵒᵖ ⥤ Cat_{S'}` are stable under `(max w v)`-small
   `Cardinal.lift.{v, w} κ_stab`-filtered colimits.

Then the large diagram `a ↦ (J_!(𝒜_f^{C_a}))[W_a⁻¹]` formed with the transported pushout
attachment `liftLocalizationInterval J i` in `Aᵒᵖ ⥤ Cat_{S'}` exhibits its value at `⊤` as a
homotopy limit of its restriction to `A₀ = A \ {⊤}`.

Neither `hlift` nor `hstab` supplies A.3.5.1 interval recognition in `Cat_{S'}`; under the
additional explicit cofibration and weak-equivalence preservation comparisons on `(i, e)`,
`TransportedLocalizationInterval.lean` identifies `liftLocalizationInterval J i` as an A.3.5.1
localization interval in `Cat_{S'}` and transfers the homotopy-limit conclusion to any A.3.5.1
localization interval in `Cat_{S'}`. -/
theorem IsExcellentModelCategory.largeLocalizedDiagram_isHomotopyLimit
    (hS : IsExcellentModelCategory S) (hS' : IsExcellentModelCategory S')
    (J : S ⥤ S') [J.Monoidal] [PreservesColimitsOfSize.{w, w} J]
    (𝒜 : Type a) [Category.{w} 𝒜] [EnrichedOrdinaryCategory S 𝒜] [ModelCategory 𝒜]
    [Small.{max w v} 𝒜]
    (hA : IsCombinatorialModelCategory.{w} 𝒜) (hAe : IsEnrichedModelCategory S 𝒜)
    {A : Type w} [PartialOrder A] [OrderTop A] (C : A ⥤ EnrichedCat.{w, u, w} S)
    [∀ a, ModelCategory (EnrichedFunctorCategory S (C.obj a) 𝒜)]
    (hP : ∀ a, IsProjectiveModel S (C.obj a) 𝒜)
    {E : EnrichedCat.{w, u, w} S} (i : walkingArrow (𝟙_ S) ⟶ E) (e : E ⟶ walkingIsomorphism S)
    (he : i ≫ e = walkingArrowToIsomorphism S)
    (hi : letI := hS.enrichedModel; Cofibration i)
    (hwe : letI := hS.enrichedModel; WeakEquivalence e)
    (hb : letI := hS.enrichedModel; letI := hS.hasColimitsOfSize_enrichedCat
      IsHomotopyColimit (topCocone C))
    (hlift :
      letI := hS.enrichedModel
      letI := hS.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{w, u, w} S)
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∀ (D : Aᵒᵖ ⥤ EnrichedCat.{w, u, w} S),
        IsHomotopyLimit (topCone D) → IsHomotopyLimit (topCone (D ⋙ changeBaseLift.{w, v} J)))
    (hstab :
      letI := hS'.enrichedModel
      letI := hS'.isLocallyPresentable_enrichedCat
      letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
      letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
        hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
      ∃ κ_stab : Cardinal.{w}, ∀ (κ : Cardinal.{w}) [Fact κ.IsRegular], κ_stab ≤ κ →
        letI : Fact (Cardinal.lift.{v, w} κ).IsRegular := ⟨Cardinal.IsRegular.lift Fact.out⟩
        ∀ (I : Type (max w v)) [SmallCategory I] [IsCardinalFiltered I (Cardinal.lift.{v, w} κ)]
          (Z : I ⥤ Aᵒᵖ ⥤ EnrichedCat.{max w v, u', max w v} S') (c : Cocone Z),
          IsColimit c → (∀ j, IsHomotopyLimit (topCone (Z.obj j))) →
            IsHomotopyLimit (topCone c.pt)) :
    letI := hS'.enrichedModel
    letI := hS'.isLocallyPresentable_enrichedCat
    letI := hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
    letI : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
      hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
    letI := hS'.hasColimitsOfSize_enrichedCat
    letI : PreservesColimitsOfSize.{0, 0} J := preservesSmallestColimits_of_preservesColimits J
    IsHomotopyLimit (topCone (largeLocalizedDiagram.{w, v} J hAe C hP
      (liftLocalizationInterval.{w, v} J i))) := by
  let := hS'.enrichedModel
  let := hS'.isLocallyPresentable_enrichedCat
  let := hS'.hasColimitsOfSize_enrichedCat
  have : HasLimitsOfSize.{max w v, max w v} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSize_of_isLocallyPresentable (C := EnrichedCat.{max w v, u', max w v} S')
  have : HasLimitsOfSize.{w, w} (EnrichedCat.{max w v, u', max w v} S') :=
    hasLimitsOfSizeShrink.{w, w, max w v, max w v} _
  exact hS.largeLocalizedDiagram_isHomotopyLimit_of_model J 𝒜 hA hAe C hP
    i e he hi hwe hb hlift hstab

end LargeCorollary

end

end HigherToposTheory.EnrichedModel
