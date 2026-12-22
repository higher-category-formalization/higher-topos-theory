module

public import HigherToposTheory.Chapter1.CartesianKanMonoidalModel
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import Mathlib.CategoryTheory.Enriched.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment

/-!
# Simplicial model compatibility for projective Kan–Quillen diagram categories

For any small category `J`, the functor category `J ⥤ SSet.{u}` carries the
standard simplicial enrichment via ends of pointwise simplicial mapping spaces,
together with pointwise Cartesian tensors `(F ⊗ K).obj j = F.obj j ⊗ K` and
pointwise internal-hom cotensors `(K ⋔ G).obj j = (ihom K).obj (G.obj j)`.

Evaluating cotensor pullback comparisons pointwise reduces the
pushout-product axiom for `projectiveKanQuillenModelCategory J` directly to
the Cartesian monoidal model structure `kanQuillen_cartesian_pushoutProduct`
on `SSet.{u}` via the tensor–cotensor parametrized adjunction.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra Opposite MorphismProperty
open MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit.Dugger

noncomputable section

attribute [local instance] kanQuillenModelCategory projectiveKanQuillenModelCategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

private theorem uncurry_comp_tensor {X Y Z K L : SSet.{u}}
    (g : K ⟶ (ihom X).obj Y) (f : L ⟶ (ihom Y).obj Z) :
    uncurry ((g ⊗ₘ f) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X K L).inv ≫ (uncurry g ⊗ₘ f) ≫ (ihom.ev Y).app Z := by
  rw [uncurry_natural_left, MonoidalClosed.comp, uncurry_curry, uncurry_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, k, l⟩
  rfl

/-- The standard `SSet`-enrichment on diagram categories `J ⥤ SSet.{u}`,
given by the end of pointwise simplicial mapping spaces. -/
@[instance_reducible]
def projectivePresheafEnrichedOrdinaryCategory (J : Type u) [SmallCategory J] :
    EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} (J := J) (C := SSet.{u})

/-- Pointwise Cartesian tensor of a simplicial diagram by a simplicial set. -/
@[expose] def projectivePresheafTensor (J : Type u) [SmallCategory J] :
    (J ⥤ SSet.{u}) ⥤ SSet.{u} ⥤ (J ⥤ SSet.{u}) where
  obj F :=
    { obj K := F ⋙ (curriedTensor SSet.{u}).flip.obj K
      map {K₁ K₂} k :=
        { app j := F.obj j ◁ k
          naturality i j f := by
            change (F.map f ▷ K₁) ≫ (F.obj j ◁ k) = (F.obj i ◁ k) ≫ (F.map f ▷ K₂)
            exact (whisker_exchange (F.map f) k).symm }
      map_id K := by
        apply NatTrans.ext
        funext j
        exact MonoidalCategory.whiskerLeft_id _ _
      map_comp k₁ k₂ := by
        apply NatTrans.ext
        funext j
        exact MonoidalCategory.whiskerLeft_comp _ _ _ }
  map {F₁ F₂} α :=
    { app K :=
        { app j := α.app j ▷ K
          naturality i j f := by
            change (F₁.map f ▷ K) ≫ (α.app j ▷ K) = (α.app i ▷ K) ≫ (F₂.map f ▷ K)
            rw [← comp_whiskerRight, ← comp_whiskerRight, α.naturality f] }
      naturality K₁ K₂ k := by
        apply NatTrans.ext
        funext j
        change (α.app j ▷ K₁) ≫ (F₂.obj j ◁ k) = (F₁.obj j ◁ k) ≫ (α.app j ▷ K₂)
        exact (whisker_exchange (α.app j) k).symm }
  map_id F := by
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext j
    exact MonoidalCategory.id_whiskerRight _ _
  map_comp α β := by
    apply NatTrans.ext
    funext K
    apply NatTrans.ext
    funext j
    exact comp_whiskerRight _ _ _

/-- Pointwise internal-hom cotensor of a simplicial diagram by a simplicial set. -/
@[expose] def projectivePresheafCotensor (J : Type u) [SmallCategory J] :
    SSet.{u}ᵒᵖ ⥤ (J ⥤ SSet.{u}) ⥤ (J ⥤ SSet.{u}) where
  obj K :=
    { obj G := G ⋙ ihom K.unop
      map β := Functor.whiskerRight β (ihom K.unop)
      map_id _ := Functor.whiskerRight_id _
      map_comp _ _ := Functor.whiskerRight_comp _ _ _ }
  map k :=
    { app G := Functor.whiskerLeft G (MonoidalClosed.pre k.unop)
      naturality _ _ β := by
        apply NatTrans.ext
        funext j
        exact ((MonoidalClosed.pre k.unop).naturality (β.app j)).symm }
  map_id K := by
    apply NatTrans.ext
    funext G
    apply NatTrans.ext
    funext j
    simp [MonoidalClosed.pre_id]
  map_comp k₁ k₂ := by
    apply NatTrans.ext
    funext G
    apply NatTrans.ext
    funext j
    change (MonoidalClosed.pre (k₂.unop ≫ k₁.unop)).app (G.obj j) =
      (MonoidalClosed.pre k₁.unop).app (G.obj j) ≫ (MonoidalClosed.pre k₂.unop).app (G.obj j)
    rw [MonoidalClosed.pre_map]
    rfl

section Enrichment

variable (J : Type u) [SmallCategory J]

local instance : EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  projectivePresheafEnrichedOrdinaryCategory J

private abbrev eπ {F G : J ⥤ SSet.{u}} (j : J) :
    (F ⟶[SSet.{u}] G) ⟶ (ihom (F.obj j)).obj (G.obj j) :=
  end_.π (Enriched.FunctorCategory.diagram SSet.{u} F G) j

private theorem eComp_eπ (F₁ F₂ F₃ : J ⥤ SSet.{u}) (j : J) :
    eComp SSet.{u} F₁ F₂ F₃ ≫ eπ J j =
      (eπ J j ⊗ₘ eπ J j) ≫ MonoidalClosed.comp (F₁.obj j) (F₂.obj j) (F₃.obj j) :=
  Enriched.FunctorCategory.enrichedComp_π SSet.{u} F₁ F₂ F₃ j

private theorem eHomWhiskerLeft_eπ {F G₁ G₂ : J ⥤ SSet.{u}} (β : G₁ ⟶ G₂) (j : J) :
    eHomWhiskerLeft SSet.{u} F β ≫ eπ J j =
      eπ J j ≫ (ihom (F.obj j)).map (β.app j) := by
  dsimp [eHomWhiskerLeft]
  rw [Category.assoc, Category.assoc, eComp_eπ]
  rw [tensorHom_def'_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  have hb : eHomEquiv SSet.{u} β ≫ eπ J j = eHomEquiv SSet.{u} (β.app j) :=
    Enriched.FunctorCategory.homEquiv_apply_π SSet.{u} β j
  rw [hb, ← tensorHom_def'_assoc]
  have h1 : (ρ_ (F ⟶[SSet.{u}] G₁)).inv ≫ (eπ J j ⊗ₘ eHomEquiv SSet.{u} (β.app j)) =
      eπ J j ≫ (ρ_ ((ihom (F.obj j)).obj (G₁.obj j))).inv ≫
        ((ihom (F.obj j)).obj (G₁.obj j)) ◁ eHomEquiv SSet.{u} (β.app j) := by
    rw [tensorHom_def, ← rightUnitor_inv_naturality_assoc]
  rw [reassoc_of% h1]
  exact congrArg (eπ J j ≫ ·)
    (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft (C := SSet.{u}) (F.obj j) (β.app j))

private theorem eHomWhiskerRight_eπ {F₁ F₂ G : J ⥤ SSet.{u}} (α : F₁ ⟶ F₂) (j : J) :
    eHomWhiskerRight SSet.{u} α G ≫ eπ J j =
      eπ J j ≫ (MonoidalClosed.pre (α.app j)).app (G.obj j) := by
  dsimp [eHomWhiskerRight]
  rw [Category.assoc, Category.assoc, eComp_eπ]
  rw [tensorHom_def_assoc, ← comp_whiskerRight_assoc]
  have ha : eHomEquiv SSet.{u} α ≫ eπ J j = eHomEquiv SSet.{u} (α.app j) :=
    Enriched.FunctorCategory.homEquiv_apply_π SSet.{u} α j
  rw [ha, ← tensorHom_def_assoc]
  have h1 : (λ_ (F₂ ⟶[SSet.{u}] G)).inv ≫ (eHomEquiv SSet.{u} (α.app j) ⊗ₘ eπ J j) =
      eπ J j ≫ (λ_ ((ihom (F₂.obj j)).obj (G.obj j))).inv ≫
        eHomEquiv SSet.{u} (α.app j) ▷ ((ihom (F₂.obj j)).obj (G.obj j)) := by
    rw [tensorHom_def', ← leftUnitor_inv_naturality_assoc]
  rw [reassoc_of% h1]
  exact congrArg (eπ J j ≫ ·)
    (MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight (C := SSet.{u}) (α.app j) (G.obj j))

private def tensorHomToFun {F G : J ⥤ SSet.{u}} {K : SSet.{u}}
    (α : ((projectivePresheafTensor J).obj F).obj K ⟶ G) :
    K ⟶ (F ⟶[SSet.{u}] G) :=
  end_.lift (F := Enriched.FunctorCategory.diagram SSet.{u} F G)
    (fun j ↦ curry (α.app j : F.obj j ⊗ K ⟶ G.obj j))
    fun i j f ↦ by
      let ai : F.obj i ⊗ K ⟶ G.obj i := α.app i
      let aj : F.obj j ⊗ K ⟶ G.obj j := α.app j
      change curry ai ≫ eHomWhiskerLeft SSet.{u} (F.obj i) (G.map f) =
        curry aj ≫ eHomWhiskerRight SSet.{u} (F.map f) (G.obj j)
      rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
        MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
      apply uncurry_injective
      rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
      exact (α.naturality f).symm

private theorem tensorHomToFun_eπ {F G : J ⥤ SSet.{u}} {K : SSet.{u}}
    (α : ((projectivePresheafTensor J).obj F).obj K ⟶ G) (j : J) :
    tensorHomToFun J α ≫ eπ J j = curry (α.app j : F.obj j ⊗ K ⟶ G.obj j) :=
  end_.lift_π _ _ j

private def tensorHomInvFun {F G : J ⥤ SSet.{u}} {K : SSet.{u}}
    (φ : K ⟶ (F ⟶[SSet.{u}] G)) :
    ((projectivePresheafTensor J).obj F).obj K ⟶ G where
  app j := uncurry (φ ≫ eπ J j)
  naturality i j f := by
    change (F.map f ▷ K) ≫ uncurry (φ ≫ eπ J j) = uncurry (φ ≫ eπ J i) ≫ G.map f
    rw [← uncurry_pre_app, ← uncurry_natural_right]
    congr 1
    rw [Category.assoc, Category.assoc,
      ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight,
      ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft]
    exact congrArg (φ ≫ ·)
      (Enriched.FunctorCategory.enrichedHom_condition SSet.{u} F G f).symm

private def projectivePresheafTensorHomAdj (F : J ⥤ SSet.{u}) :
    (projectivePresheafTensor J).obj F ⊣ (eHomFunctor SSet.{u} (J ⥤ SSet.{u})).obj (op F) :=
  Adjunction.mkOfHomEquiv
    { homEquiv K G :=
        { toFun α := tensorHomToFun J α
          invFun φ := tensorHomInvFun J φ
          left_inv α := by
            apply NatTrans.ext
            funext j
            let a : F.obj j ⊗ K ⟶ G.obj j := α.app j
            change uncurry (tensorHomToFun J α ≫ eπ J j) = a
            rw [tensorHomToFun_eπ]
            exact uncurry_curry a
          right_inv φ := by
            apply end_.hom_ext
            intro j
            let φ' : K ⟶ (F ⟶[SSet.{u}] G) := φ
            change tensorHomToFun J (tensorHomInvFun J φ') ≫ eπ J j = φ' ≫ eπ J j
            rw [tensorHomToFun_eπ]
            exact curry_uncurry (φ' ≫ eπ J j) }
      homEquiv_naturality_left_symm {K₁ K₂ G} k φ := by
        apply NatTrans.ext
        funext j
        let φ' : K₂ ⟶ (F ⟶[SSet.{u}] G) := φ
        change uncurry ((k ≫ φ') ≫ eπ J j) = (F.obj j ◁ k) ≫ uncurry (φ' ≫ eπ J j)
        rw [Category.assoc, uncurry_natural_left]
      homEquiv_naturality_right {K G₁ G₂} α β := by
        apply end_.hom_ext
        intro j
        let a : F.obj j ⊗ K ⟶ G₁.obj j := α.app j
        change tensorHomToFun J (α ≫ β) ≫ eπ J j =
          (tensorHomToFun J α ≫ eHomWhiskerLeft SSet.{u} F β) ≫ eπ J j
        have h1 : tensorHomToFun J (α ≫ β) ≫ eπ J j = curry (a ≫ β.app j) :=
          tensorHomToFun_eπ J (α ≫ β) j
        have h2 : tensorHomToFun J α ≫ eπ J j = curry a := tensorHomToFun_eπ J α j
        rw [h1, Category.assoc, eHomWhiskerLeft_eπ, ← Category.assoc, h2]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_curry] }

private def projectivePresheafTensorHom :
    projectivePresheafTensor J ⊣₂ eHomFunctor SSet.{u} (J ⥤ SSet.{u}) :=
  ParametrizedAdjunction.mk' (projectivePresheafTensorHomAdj J) fun {F₁ F₂} α K G β ↦ by
    apply end_.hom_ext
    intro j
    let b : F₂.obj j ⊗ K ⟶ G.obj j := β.app j
    erw [Adjunction.mkOfHomEquiv_homEquiv, Adjunction.mkOfHomEquiv_homEquiv]
    change tensorHomToFun J (((projectivePresheafTensor J).map α).app K ≫ β) ≫ eπ J j =
      (tensorHomToFun J β ≫ eHomWhiskerRight SSet.{u} α G) ≫ eπ J j
    have h1 : tensorHomToFun J (((projectivePresheafTensor J).map α).app K ≫ β) ≫ eπ J j =
        curry ((α.app j ▷ K) ≫ b) :=
      tensorHomToFun_eπ J (((projectivePresheafTensor J).map α).app K ≫ β) j
    have h2 : tensorHomToFun J β ≫ eπ J j = curry b := tensorHomToFun_eπ J β j
    rw [h1, Category.assoc, eHomWhiskerRight_eπ, ← Category.assoc, h2]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry]

private def projectivePresheafTensorCotensorAdj (K : SSet.{u}) :
    (projectivePresheafTensor J).flip.obj K ⊣ (projectivePresheafCotensor J).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv F G :=
        { toFun α :=
            let a (j : J) : F.obj j ⊗ K ⟶ G.obj j := α.app j
            { app j := curry ((β_ K (F.obj j)).hom ≫ a j)
              naturality i j f := by
                change F.map f ≫ curry ((β_ K (F.obj j)).hom ≫ a j) =
                  curry ((β_ K (F.obj i)).hom ≫ a i) ≫ (ihom K).map (G.map f)
                apply uncurry_injective
                rw [uncurry_natural_right, uncurry_natural_left, uncurry_curry, uncurry_curry,
                  BraidedCategory.braiding_naturality_right_assoc, Category.assoc]
                exact congrArg ((β_ K (F.obj i)).hom ≫ ·) (α.naturality f) }
          invFun γ :=
            let c (j : J) : F.obj j ⟶ (ihom K).obj (G.obj j) := γ.app j
            { app j := (β_ (F.obj j) K).hom ≫ uncurry (c j)
              naturality i j f := by
                change (F.map f ▷ K) ≫ (β_ (F.obj j) K).hom ≫ uncurry (c j) =
                  ((β_ (F.obj i) K).hom ≫ uncurry (c i)) ≫ G.map f
                rw [BraidedCategory.braiding_naturality_left_assoc,
                  Category.assoc, ← uncurry_natural_left, ← uncurry_natural_right]
                have hn : F.map f ≫ c j = c i ≫ (ihom K).map (G.map f) := γ.naturality f
                rw [hn] }
          left_inv α := by
            apply NatTrans.ext
            funext j
            let a : F.obj j ⊗ K ⟶ G.obj j := α.app j
            change (β_ (F.obj j) K).hom ≫ uncurry (curry ((β_ K (F.obj j)).hom ≫ a)) = a
            rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
          right_inv γ := by
            apply NatTrans.ext
            funext j
            let c : F.obj j ⟶ (ihom K).obj (G.obj j) := γ.app j
            change curry ((β_ K (F.obj j)).hom ≫ (β_ (F.obj j) K).hom ≫ uncurry c) = c
            rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry] }
      homEquiv_naturality_left_symm {F₁ F₂ G} α γ := by
        apply NatTrans.ext
        funext j
        let c : F₂.obj j ⟶ (ihom K).obj (G.obj j) := γ.app j
        change (β_ (F₁.obj j) K).hom ≫ uncurry (α.app j ≫ c) =
          (α.app j ▷ K) ≫ (β_ (F₂.obj j) K).hom ≫ uncurry c
        rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
      homEquiv_naturality_right {F G₁ G₂} α β := by
        apply NatTrans.ext
        funext j
        let a : F.obj j ⊗ K ⟶ G₁.obj j := α.app j
        change curry ((β_ K (F.obj j)).hom ≫ a ≫ β.app j) =
          curry ((β_ K (F.obj j)).hom ≫ a) ≫ (ihom K).map (β.app j)
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_curry, Category.assoc] }

private def projectivePresheafTensorCotensorParamAdj :
    (projectivePresheafTensor J).flip ⊣₂ projectivePresheafCotensor J :=
  ParametrizedAdjunction.mk' (projectivePresheafTensorCotensorAdj J) fun {K₁ K₂} k F G α ↦ by
    apply NatTrans.ext
    funext j
    let a : F.obj j ⊗ K₂ ⟶ G.obj j := α.app j
    change curry ((β_ K₁ (F.obj j)).hom ≫ (F.obj j ◁ k) ≫ a) =
      curry ((β_ K₂ (F.obj j)).hom ≫ a) ≫ (MonoidalClosed.pre k).app (G.obj j)
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc]

private theorem isIso_projectivePresheafTensor (X Y : J ⥤ SSet.{u}) (K : SSet.{u}) :
    IsIso (curry (((((projectivePresheafTensorHom J).adj X).unit.app K) ⊗ₘ
      𝟙 (((projectivePresheafTensor J).obj X).obj K ⟶[SSet.{u}] Y)) ≫
        eComp SSet.{u} X (((projectivePresheafTensor J).obj X).obj K) Y)) := by
  let XK := ((projectivePresheafTensor J).obj X).obj K
  let L := XK ⟶[SSet.{u}] Y
  let uK : K ⟶ (X ⟶[SSet.{u}] XK) := ((projectivePresheafTensorHom J).adj X).unit.app K
  let f : L ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y) :=
    curry ((uK ⊗ₘ 𝟙 L) ≫ eComp SSet.{u} X XK Y)
  let πX (j : J) : (X ⟶[SSet.{u}] XK) ⟶ (ihom (X.obj j)).obj (X.obj j ⊗ K) := eπ J j
  let πL (j : J) : L ⟶ (ihom (X.obj j ⊗ K)).obj (Y.obj j) := eπ J j
  have hunit (j : J) : uK ≫ πX j = curry (𝟙 (X.obj j ⊗ K)) :=
    tensorHomToFun_eπ J (𝟙 XK) j
  have hf_proj (j : J) :
      uncurry (uncurry f ≫ eπ J j) = (α_ (X.obj j) K L).inv ≫ uncurry (πL j) := by
    dsimp only [f]
    rw [uncurry_curry, Category.assoc]
    have hce : eComp SSet.{u} X XK Y ≫ eπ J j =
        (πX j ⊗ₘ πL j) ≫ MonoidalClosed.comp (X.obj j) (X.obj j ⊗ K) (Y.obj j) :=
      eComp_eπ J X XK Y j
    rw [hce, tensorHom_comp_tensorHom_assoc, hunit j, Category.id_comp,
      uncurry_comp_tensor, uncurry_curry, id_tensorHom, uncurry_eq]
  let g : (ihom K).obj (X ⟶[SSet.{u}] Y) ⟶ L :=
    end_.lift (F := Enriched.FunctorCategory.diagram SSet.{u} XK Y)
      (fun j ↦ curry ((α_ (X.obj j) K _).hom ≫
        uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j)))
      (fun i j u ↦ by
        change curry ((α_ (X.obj i) K _).hom ≫
            uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J i)) ≫
            eHomWhiskerLeft SSet.{u} (X.obj i ⊗ K) (Y.map u) =
          curry ((α_ (X.obj j) K _).hom ≫
            uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j)) ≫
            eHomWhiskerRight SSet.{u} (X.map u ▷ K) (Y.obj j)
        rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
          MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry,
          Category.assoc, ← uncurry_natural_right, associator_naturality_left_assoc,
          ← uncurry_pre_app]
        congr 2
        rw [Category.assoc, Category.assoc,
          ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
          ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
        exact congrArg ((ihom.ev K).app _ ≫ ·)
          (Enriched.FunctorCategory.enrichedHom_condition SSet.{u} X Y u))
  have hg_proj (j : J) :
      uncurry (g ≫ πL j) =
        (α_ (X.obj j) K _).hom ≫ uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j) := by
    have h1 : g ≫ πL j = curry ((α_ (X.obj j) K _).hom ≫
        uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j)) := end_.lift_π _ _ j
    rw [h1, uncurry_curry]
  change IsIso f
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply end_.hom_ext
    intro j
    change (f ≫ g) ≫ πL j = 𝟙 L ≫ πL j
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, hg_proj j, Category.id_comp,
      associator_naturality_right_assoc, ← uncurry_natural_left, ← Category.assoc,
      ← uncurry_eq f, hf_proj j, Iso.hom_inv_id_assoc]
  · apply uncurry_injective
    apply end_.hom_ext
    intro j
    change uncurry (g ≫ f) ≫ eπ J j = uncurry (𝟙 _) ≫ eπ J j
    apply uncurry_injective
    rw [uncurry_natural_left (f := g), Category.assoc, uncurry_natural_left, hf_proj j,
      associator_inv_naturality_right_assoc, ← uncurry_natural_left, hg_proj j,
      Iso.inv_hom_id_assoc]
    conv_rhs => rw [uncurry_eq (𝟙 _), MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem isIso_projectivePresheafCotensor (X Y : J ⥤ SSet.{u}) (K : SSet.{u}) :
    IsIso (curry ((β_ K (X ⟶[SSet.{u}] ((projectivePresheafCotensor J).obj (op K)).obj Y)).hom ≫
      (X ⟶[SSet.{u}] ((projectivePresheafCotensor J).obj (op K)).obj Y) ◁
        (projectivePresheafTensorHom J).homEquiv
          (((projectivePresheafTensorCotensorParamAdj J).adj K).counit.app Y) ≫
      eComp SSet.{u} X (((projectivePresheafCotensor J).obj (op K)).obj Y) Y)) := by
  let YK := ((projectivePresheafCotensor J).obj (op K)).obj Y
  let M := X ⟶[SSet.{u}] YK
  let cK : K ⟶ (YK ⟶[SSet.{u}] Y) :=
    (projectivePresheafTensorHom J).homEquiv
      (((projectivePresheafTensorCotensorParamAdj J).adj K).counit.app Y)
  let f : M ⟶ (ihom K).obj (X ⟶[SSet.{u}] Y) :=
    curry ((β_ K M).hom ≫ (M ◁ cK) ≫ eComp SSet.{u} X YK Y)
  let πM (j : J) : M ⟶ (ihom (X.obj j)).obj ((ihom K).obj (Y.obj j)) := eπ J j
  let πY (j : J) : (YK ⟶[SSet.{u}] Y) ⟶ (ihom ((ihom K).obj (Y.obj j))).obj (Y.obj j) := eπ J j
  have hcounit (j : J) :
      cK ≫ πY j =
        curry ((β_ ((ihom K).obj (Y.obj j)) K).hom ≫ (ihom.ev K).app (Y.obj j)) := by
    have h1 : cK ≫ πY j =
        curry ((((projectivePresheafTensorCotensorParamAdj J).adj K).counit.app Y).app j :
          (ihom K).obj (Y.obj j) ⊗ K ⟶ Y.obj j) := by
      dsimp only [cK, projectivePresheafTensorHom, ParametrizedAdjunction.homEquiv,
        ParametrizedAdjunction.mk', projectivePresheafTensorHomAdj]
      erw [Adjunction.mkOfHomEquiv_homEquiv]
      exact tensorHomToFun_eπ J (((projectivePresheafTensorCotensorParamAdj J).adj K).counit.app Y) j
    rw [h1]
    change curry ((β_ ((ihom K).obj (Y.obj j)) K).hom ≫ uncurry (𝟙 ((ihom K).obj (Y.obj j)))) = _
    rw [uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]
  let fwd (A B C : SSet.{u}) : A ⊗ (B ⊗ C) ⟶ B ⊗ (A ⊗ C) :=
    (α_ A B C).inv ≫ ((β_ A B).hom ▷ C) ≫ (α_ B A C).hom
  have hfwd_inv (A B C : SSet.{u}) : fwd A B C ≫ fwd B A C = 𝟙 _ := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b, c⟩
    rfl
  have hfwd_nat₃ {A B C₁ C₂ : SSet.{u}} (h : C₁ ⟶ C₂) :
      (A ◁ (B ◁ h)) ≫ fwd A B C₂ = fwd A B C₁ ≫ (B ◁ (A ◁ h)) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b, c⟩
    rfl
  have hf_proj (j : J) :
      uncurry (uncurry f ≫ eπ J j) = fwd (X.obj j) K M ≫ uncurry (uncurry (πM j)) := by
    dsimp only [f]
    rw [uncurry_curry, Category.assoc, Category.assoc]
    have hce : eComp SSet.{u} X YK Y ≫ eπ J j =
        (πM j ⊗ₘ πY j) ≫ MonoidalClosed.comp (X.obj j) ((ihom K).obj (Y.obj j)) (Y.obj j) :=
      eComp_eπ J X YK Y j
    rw [hce, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp, hcounit j,
      uncurry_natural_left, uncurry_comp_tensor, tensorHom_def, Category.assoc, Category.assoc]
    have hbraid : ((ihom K).obj (Y.obj j) ◁
          curry ((β_ ((ihom K).obj (Y.obj j)) K).hom ≫ (ihom.ev K).app (Y.obj j))) ≫
        (ihom.ev ((ihom K).obj (Y.obj j))).app (Y.obj j) =
        (β_ ((ihom K).obj (Y.obj j)) K).hom ≫ (ihom.ev K).app (Y.obj j) :=
      (uncurry_eq _).symm.trans (uncurry_curry _)
    rw [hbraid, BraidedCategory.braiding_naturality_left_assoc, ← uncurry_eq]
    have hsw : (X.obj j ◁ (β_ K M).hom) ≫ (α_ (X.obj j) M K).inv ≫ (β_ (X.obj j ⊗ M) K).hom =
        fwd (X.obj j) K M := by
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨x, k, m⟩
      rfl
    simpa only [fwd, Category.assoc] using congrArg (· ≫ uncurry (uncurry (πM j))) hsw
  let g : (ihom K).obj (X ⟶[SSet.{u}] Y) ⟶ M :=
    end_.lift (F := Enriched.FunctorCategory.diagram SSet.{u} X YK)
      (fun j ↦ curry (curry (fwd K (X.obj j) _ ≫
        uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j))))
      (fun i j u ↦ by
        change curry (curry (fwd K (X.obj i) _ ≫
            uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J i))) ≫
            eHomWhiskerLeft SSet.{u} (X.obj i) ((ihom K).map (Y.map u)) =
          curry (curry (fwd K (X.obj j) _ ≫
            uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j))) ≫
            eHomWhiskerRight SSet.{u} (X.map u) ((ihom K).obj (Y.obj j))
        rw [MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
          MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_pre_app, uncurry_curry]
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry]
        conv_rhs => rw [uncurry_natural_left, uncurry_curry]
        rw [Category.assoc, ← uncurry_natural_right]
        have hnat : (K ◁ (X.map u ▷ (ihom K).obj (X ⟶[SSet.{u}] Y))) ≫ fwd K (X.obj j) _ =
            fwd K (X.obj i) _ ≫ (X.map u ▷ (K ⊗ (ihom K).obj (X ⟶[SSet.{u}] Y))) := by
          apply SSet.hom_ext
          intro d
          apply ConcreteCategory.hom_ext
          rintro ⟨k, x, m⟩
          rfl
        conv_rhs => rw [← Category.assoc, hnat, Category.assoc, ← uncurry_pre_app]
        change fwd K (X.obj i) _ ≫ _ = fwd K (X.obj i) _ ≫ _
        congr 2
        rw [Category.assoc, Category.assoc,
          ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerLeft,
          ← MonoidalClosed.enrichedOrdinaryCategorySelf_eHomWhiskerRight]
        exact congrArg ((ihom.ev K).app _ ≫ ·)
          (Enriched.FunctorCategory.enrichedHom_condition SSet.{u} X Y u))
  have hg_proj (j : J) :
      uncurry (uncurry (g ≫ πM j)) =
        fwd K (X.obj j) _ ≫ uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j) := by
    have h1 : g ≫ πM j = curry (curry (fwd K (X.obj j) _ ≫
        uncurry ((ihom.ev K).app (X ⟶[SSet.{u}] Y) ≫ eπ J j))) := end_.lift_π _ _ j
    rw [h1, uncurry_curry, uncurry_curry]
  change IsIso f
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply end_.hom_ext
    intro j
    change (f ≫ g) ≫ πM j = 𝟙 M ≫ πM j
    apply uncurry_injective
    apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, uncurry_natural_left, hg_proj j,
      Category.id_comp, ← Category.assoc, hfwd_nat₃ f, Category.assoc,
      ← uncurry_natural_left, ← Category.assoc, ← uncurry_eq f, hf_proj j,
      ← Category.assoc, hfwd_inv, Category.id_comp]
  · apply uncurry_injective
    apply end_.hom_ext
    intro j
    change uncurry (g ≫ f) ≫ eπ J j = uncurry (𝟙 _) ≫ eπ J j
    apply uncurry_injective
    rw [uncurry_natural_left (f := g), Category.assoc, uncurry_natural_left, hf_proj j,
      ← Category.assoc, hfwd_nat₃ g, Category.assoc, ← uncurry_natural_left,
      ← uncurry_natural_left, hg_proj j, ← Category.assoc, hfwd_inv, Category.id_comp]
    conv_rhs => rw [uncurry_eq (𝟙 _), MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- Pointwise tensors and cotensors for the `SSet`-enrichment on `J ⥤ SSet.{u}`. -/
def projectivePresheafTensorCotensor : SimplicialTensorCotensor (C := J ⥤ SSet.{u}) where
  tensor := projectivePresheafTensor J
  cotensor := projectivePresheafCotensor J
  tensorHom := projectivePresheafTensorHom J
  tensorCotensor := projectivePresheafTensorCotensorParamAdj J
  isIso_tensor := isIso_projectivePresheafTensor J
  isIso_cotensor := isIso_projectivePresheafCotensor J

@[simp]
theorem projectivePresheafTensorCotensor_tensor :
    (projectivePresheafTensorCotensor J).tensor = projectivePresheafTensor J := by rfl

@[simp]
theorem projectivePresheafTensorCotensor_cotensor :
    (projectivePresheafTensorCotensor J).cotensor = projectivePresheafCotensor J := by rfl

private def ssetTensorCotensorAdj (K : SSet.{u}) :
    (curriedTensor SSet.{u}).flip.obj K ⊣ (MonoidalClosed.internalHom (C := SSet.{u})).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv X Y :=
        { toFun f :=
            let f' : X ⊗ K ⟶ Y := f
            curry ((β_ K X).hom ≫ f')
          invFun g :=
            let g' : X ⟶ (ihom K).obj Y := g
            (β_ X K).hom ≫ uncurry g'
          left_inv f := by
            let f' : X ⊗ K ⟶ Y := f
            change (β_ X K).hom ≫ uncurry (curry ((β_ K X).hom ≫ f')) = f'
            rw [uncurry_curry, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
          right_inv g := by
            let g' : X ⟶ (ihom K).obj Y := g
            change curry ((β_ K X).hom ≫ (β_ X K).hom ≫ uncurry g') = g'
            rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry] }
      homEquiv_naturality_left_symm f g := by
        let g' : _ ⟶ (ihom K).obj _ := g
        change (β_ _ K).hom ≫ uncurry (f ≫ g') = (f ▷ K) ≫ (β_ _ K).hom ≫ uncurry g'
        rw [uncurry_natural_left, BraidedCategory.braiding_naturality_left_assoc]
      homEquiv_naturality_right f g := by
        let f' : _ ⊗ K ⟶ _ := f
        change curry ((β_ K _).hom ≫ f' ≫ g) = curry ((β_ K _).hom ≫ f') ≫ (ihom K).map g
        apply uncurry_injective
        rw [uncurry_natural_right, uncurry_curry, uncurry_curry, Category.assoc] }

private def ssetTensorCotensorParamAdj :
    (curriedTensor SSet.{u}).flip ⊣₂ MonoidalClosed.internalHom (C := SSet.{u}) :=
  ParametrizedAdjunction.mk' ssetTensorCotensorAdj fun {K₁ K₂} k X Y f ↦ by
    let f' : X ⊗ K₂ ⟶ Y := f
    change curry ((β_ K₁ X).hom ≫ (X ◁ k) ≫ f') =
      curry ((β_ K₂ X).hom ≫ f') ≫ (MonoidalClosed.pre k).app Y
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry,
      BraidedCategory.braiding_naturality_left_assoc]

private theorem ssetCotensor_pullback_fibration
    {K L X Y : SSet.{u}} (j : K ⟶ L) [Mono j] (p : X ⟶ Y)
    (Q : (MonoidalClosed.internalHom (C := SSet.{u})).PullbackObjObj j p)
    (hp : fibrations SSet.{u} p) :
    fibrations SSet.{u} Q.π ∧
      ((anodyneExtensions j ∨ weakEquivalences SSet.{u} p) →
        trivialFibrations SSet.{u} Q.π) := by
  have hcj : Cofibration j := (modelCategoryQuillen.cofibration_iff j).2 inferInstance
  constructor
  · rw [← trivialCofibrations_rlp]
    intro A B i hi
    let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
    have hci : Cofibration i := (cofibration_iff i).2 hi.1
    have hwi : WeakEquivalence i := (weakEquivalence_iff i).2 hi.2
    have hP := (kanQuillen_cartesian_pushoutProduct P hci hcj).2 (Or.inl hwi)
    exact (ssetTensorCotensorParamAdj.hasLiftingProperty_iff P.flip Q).1
      (hasLiftingProperty_of_wfs (W₁ := trivialCofibrations SSet.{u}) _ _ hP hp)
  · intro hw
    rw [← cofibrations_rlp]
    intro A B i hi
    let P := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
    have hci : Cofibration i := (cofibration_iff i).2 hi
    have hP := kanQuillen_cartesian_pushoutProduct P hci hcj
    apply (ssetTensorCotensorParamAdj.hasLiftingProperty_iff P.flip Q).1
    rcases hw with hj | hwp
    · have hwj : WeakEquivalence j := (weakEquivalence_iff j).2
        ((anodyneExtensions_iff_mono_and_simplicialGeometricWeakEquivalences j).1 hj).2
      exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations SSet.{u}) _ _
        (hP.2 (Or.inr hwj)) hp
    · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations SSet.{u}) _ _
        ((cofibration_iff _).1 hP.1) ⟨hp, hwp⟩

private def evaluateCotensorPullback {K L : SSet.{u}} {X Y : J ⥤ SSet.{u}}
    (j : K ⟶ L) (p : X ⟶ Y)
    (Q : (projectivePresheafCotensor J).PullbackObjObj j p) (x : J) :
    (MonoidalClosed.internalHom (C := SSet.{u})).PullbackObjObj j (p.app x) where
  pt := Q.pt.obj x
  fst := Q.fst.app x
  snd := Q.snd.app x
  isPullback := Q.isPullback.map ((evaluation J SSet.{u}).obj x)
  π := Q.π.app x
  π_fst := NatTrans.congr_app Q.π_fst x
  π_snd := NatTrans.congr_app Q.π_snd x

/-- The pointwise simplicial tensors and cotensors are compatible with the
projective Kan–Quillen model structure on `J ⥤ SSet.{u}`. -/
theorem projectivePresheafTensorCotensor_isModelCompatible :
    (projectivePresheafTensorCotensor J).IsModelCompatible := by
  let T := projectivePresheafTensorCotensor J
  have hcot : ∀ ⦃K L : SSet.{u}⦄ ⦃X Y : J ⥤ SSet.{u}⦄ (j : K ⟶ L) [Mono j] (p : X ⟶ Y),
      fibrations (J ⥤ SSet.{u}) p →
      fibrations (J ⥤ SSet.{u}) (T.cotensorComparison j p) ∧
        ((anodyneExtensions j ∨ weakEquivalences (J ⥤ SSet.{u}) p) →
          trivialFibrations (J ⥤ SSet.{u}) (T.cotensorComparison j p)) := by
    intro K L X Y j _ p hp
    let Q := Functor.PullbackObjObj.ofHasPullback T.cotensor j p
    have hpx (x : J) : fibrations SSet.{u} (p.app x) := by
      rw [projectiveKanQuillenModelCategory_fibrations] at hp
      exact hp x
    have hx (x : J) := ssetCotensor_pullback_fibration j (p.app x)
      (evaluateCotensorPullback J j p Q x) (hpx x)
    constructor
    · rw [projectiveKanQuillenModelCategory_fibrations]
      exact fun x ↦ (hx x).1
    · intro hw
      refine ⟨?_, ?_⟩
      · rw [projectiveKanQuillenModelCategory_fibrations]
        exact fun x ↦ (hx x).1
      · rw [projectiveKanQuillenModelCategory_weakEquivalences]
        intro x
        apply ((hx x).2 _).2
        rcases hw with hj | hwp
        · exact Or.inl hj
        · rw [projectiveKanQuillenModelCategory_weakEquivalences] at hwp
          exact Or.inr (hwp x)
  have hppc : T.PushoutProductCofibration := by
    intro A B K L i j hi hj
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro X Y p hp
    apply (T.hasLiftingProperty_cotensorComparison i j p).2
    have hq := (hcot j p hp.1).2 (Or.inr hp.2)
    exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations (J ⥤ SSet.{u})) _ _
      ((cofibration_iff i).1 hi) hq
  refine ⟨hppc, ?_⟩
  intro A B K L i j hi hj hw
  rw [← fibrations_llp]
  intro X Y p hp
  apply (T.hasLiftingProperty_cotensorComparison i j p).2
  have hq := hcot j p hp
  rcases hw with hwi | hwj
  · exact hasLiftingProperty_of_wfs (W₁ := trivialCofibrations (J ⥤ SSet.{u})) _ _
      ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hwi⟩ hq.1
  · exact hasLiftingProperty_of_wfs (W₂ := trivialFibrations (J ⥤ SSet.{u})) _ _
      ((cofibration_iff i).1 hi) (hq.2 (Or.inl hwj))

/-- The projective Kan–Quillen diagram model category `J ⥤ SSet.{u}` is a
simplicial model category for the standard end-enrichment. -/
theorem projectivePresheaf_isSimplicialModelCategory :
    IsSimplicialModelCategory.{u} (J ⥤ SSet.{u}) :=
  ⟨projectivePresheafTensorCotensor J, projectivePresheafTensorCotensor_isModelCompatible J⟩

end Enrichment

end

end HigherToposTheory.WeakExponentialLimit.Dugger
