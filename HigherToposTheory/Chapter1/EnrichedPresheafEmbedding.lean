module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomObjects
public import HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
public import HigherToposTheory.Chapter2.SimplicialPresheafProjectiveModel

/-!
# Ambient simplicial presheaf embedding of a simplicial category (HTT Remark 1.2.6.2)

Formalizes the ambient enriched Yoneda embedding step of
[HTT Remark 1.2.6.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=56)
(April 9, 2017, printed p. 38) for a small simplicial category `B : SmallSimplicialCategory.{u}`
in its common universe `u` (Hub `#3804`):

1. **Representable simplicial presheaves**: `representablePresheaf B a := enrichedHomPresheaf (𝟙 B) a`
   and `representableDiagram B a := ⟨representablePresheaf B a⟩` inside the mounted Book category
   `SimplicialPresheafDiagram B`, with action equal to the original enriched composition
   (`representablePresheaf_action`).
2. **All-degree enriched Yoneda isomorphism on the literal Book equalizer**:
   - `representableEnrichedNatTransYonedaIso` identifies Mathlib's `enrichedNatTransYoneda` on two
     representable presheaves with `yoneda.obj (a ⟶[SSet.{u}] b)` for all simplicial parameters
     `K : SSet.{u}`.
   - `representableDiagramEnrichedHomIso` identifies the mounted Book end
     `EnrichedFunctorCategory.diagramEnrichedHom (representablePresheaf B a) (representablePresheaf B b)`
     directly with `a ⟶[SSet.{u}] b` in `SSet.{u}`, with inverse projection equal to
     `MonoidalClosed.curry (eComp SSet.{u} x a b)` (`representableDiagramEnrichedHomIso_inv_projection`).
   - `representableDiagramEnrichedHomIso_inv_id` and `representableDiagramEnrichedHomIso_inv_comp`
     verify compatibility with the literal componentwise identity (`diagramEnrichedId`) and
     composition (`diagramEnrichedComp`) on `diagramEnrichedHom`, without declaring a competing
     `EnrichedCategory` or model-compatibility instance (leaving enriched model compatibility
     `A.3.3.4` to Hub `#3261` / PR `#1472`).
3. **Projective cofibrancy and fibrancy**: in the mounted projective Kan–Quillen model structure
   (`SimplicialPresheafDiagram.exists_projectiveModelCategory B`), every representable diagram
   `representableDiagram B a` is projectively cofibrant
   (`projectiveCofibrations_initial_to_representableDiagram`,
   `isCofibrant_representableDiagram_of_projectiveModel`), and it is projectively fibrant if and
   only if every hom simplicial set `x ⟶[SSet.{u}] a` is a Kan complex
   (`isFibrant_representableDiagram_iff_of_projectiveModel`).

Scope boundary: this module establishes the all-degree enriched Yoneda identification and
projective cofibrancy/fibrancy of representables on `origin/main`; enriched model compatibility
of the ambient diagram category (HTT Proposition A.3.3.4, Hub `#3261`) and straightening of
coherent diagrams (HTT Proposition 4.2.4.4 / Corollary 4.2.4.7) are tracked separately.
-/

public section

open CategoryTheory BraidedCategory EnrichedCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.SimplicialPresheafDiagram
open scoped Simplicial

universe u

namespace HigherToposTheory.EnrichedPresheafEmbedding

noncomputable section

set_option backward.isDefEq.respectTransparency false

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-! ### Section 1: Representable simplicial presheaves and all-degree enriched Yoneda -/

/-- The representable simplicial presheaf `x ↦ B(x, a)` using the mounted Book construction. -/
abbrev representablePresheaf (B : SmallSimplicialCategory.{u}) (a : B) :
    SimplicialPresheaf B :=
  enrichedHomPresheaf (𝟙 B) a

/-- The representable simplicial presheaf packaged as an object of `SimplicialPresheafDiagram B`. -/
abbrev representableDiagram (B : SmallSimplicialCategory.{u}) (a : B) :
    SimplicialPresheafDiagram B :=
  ⟨representablePresheaf B a⟩

/-- The enriched action of `representablePresheaf B a` is the original enriched composition of `B`. -/
theorem representablePresheaf_action (B : SmallSimplicialCategory.{u}) (a x y : B) :
    (representablePresheaf B a).action x y = eComp SSet.{u} x y a := by
  change (enrichedHomPresheaf (𝟙 B) a).action x y = _
  rw [enrichedHomPresheaf_action]
  change (𝟙 _) ▷ _ ≫ _ = _
  rw [MonoidalCategory.id_whiskerRight, Category.id_comp]
  rfl

private theorem ev_curry_app {A K Y : SSet.{u}} (f : A ⊗ K ⟶ Y)
    {d : SimplexCategoryᵒᵖ} (a : A.obj d) (k : K.obj d) :
    ((ihom.ev A).app Y).app d ⟨a, (MonoidalClosed.curry f).app d k⟩ = f.app d ⟨a, k⟩ :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (MonoidalClosed.whiskerLeft_curry_ihom_ev_app A Y f) d) ⟨a, k⟩

private theorem eId_naturality_app {B : SmallSimplicialCategory.{u}} (a : B)
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    (a ⟶[SSet.{u}] a).map k ((eId SSet.{u} a).app d PUnit.unit) =
      (eId SSet.{u} a).app e PUnit.unit :=
  (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    ((eId SSet.{u} a).naturality k) PUnit.unit).symm

private theorem eComp_naturality_app {B : SmallSimplicialCategory.{u}} (x y z : B)
    {d e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (g : (x ⟶[SSet.{u}] y).obj d) (h : (y ⟶[SSet.{u}] z).obj d) :
    (x ⟶[SSet.{u}] z).map k ((eComp SSet.{u} x y z).app d (g, h)) =
      (eComp SSet.{u} x y z).app e ((x ⟶[SSet.{u}] y).map k g, (y ⟶[SSet.{u}] z).map k h) :=
  (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    ((eComp SSet.{u} x y z).naturality k) (g, h)).symm

private theorem eComp_id_app {B : SmallSimplicialCategory.{u}} (x y : B)
    {d : SimplexCategoryᵒᵖ} (h : (x ⟶[SSet.{u}] y).obj d) :
    (eComp SSet.{u} x y y).app d (h, (eId SSet.{u} y).app d PUnit.unit) = h :=
  ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (e_comp_id SSet.{u} x y) d) h

private theorem eId_comp_app {B : SmallSimplicialCategory.{u}} (x y : B)
    {d : SimplexCategoryᵒᵖ} (h : (x ⟶[SSet.{u}] y).obj d) :
    (eComp SSet.{u} x x y).app d ((eId SSet.{u} x).app d PUnit.unit, h) = h :=
  ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (e_id_comp SSet.{u} x y) d) h

private theorem eComp_assoc_app {B : SmallSimplicialCategory.{u}} (w x y z : B)
    {d : SimplexCategoryᵒᵖ}
    (g : (w ⟶[SSet.{u}] x).obj d) (h : (x ⟶[SSet.{u}] y).obj d) (k : (y ⟶[SSet.{u}] z).obj d) :
    (eComp SSet.{u} w y z).app d ((eComp SSet.{u} w x y).app d (g, h), k) =
      (eComp SSet.{u} w x z).app d (g, (eComp SSet.{u} x y z).app d (h, k)) :=
  ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (e_assoc SSet.{u} w x y z) d) (g, h, k)

@[ext]
private structure ParameterFamily {B : SmallSimplicialCategory.{u}}
    (K : SSet.{u}) (P Q : SimplicialPresheaf B) where
  app : ∀ x : B, P.value x ⊗ K ⟶ Q.value x
  naturality : ∀ (x y : B) {d : SimplexCategoryᵒᵖ}
    (h : (x ⟶[SSet.{u}] y).obj d) (v : (P.value y).obj d) (k : K.obj d),
    (app x).app d ((P.action x y).app d (h, v), k) =
      (Q.action x y).app d (h, (app y).app d (v, k))

private def toGradedNatTrans {B : SmallSimplicialCategory.{u}}
    {K : SSet.{u}} {P Q : SimplicialPresheaf B} (m : ParameterFamily K P Q) :
    GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) P Q where
  app x := MonoidalClosed.curry (m.app x.unop)
  naturality x y := by
    apply MonoidalClosed.uncurry_injective
    simp only [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨v, k, g⟩
    change ((ihom.ev (P.value y.unop)).app (Q.value y.unop)).app d
        ⟨(P.action y.unop x.unop).app d ⟨g, v⟩, (MonoidalClosed.curry (m.app y.unop)).app d k⟩ =
      (Q.action y.unop x.unop).app d
        ⟨g, ((ihom.ev (P.value x.unop)).app (Q.value x.unop)).app d
          ⟨v, (MonoidalClosed.curry (m.app x.unop)).app d k⟩⟩
    exact (ev_curry_app (m.app y.unop) ((P.action y.unop x.unop).app d ⟨g, v⟩) k).trans
      ((m.naturality _ _ g v k).trans (congrArg
        (fun q ↦ (Q.action y.unop x.unop).app d (g, q)) (ev_curry_app (m.app x.unop) v k).symm))

private def fromGradedNatTrans {B : SmallSimplicialCategory.{u}}
    {K : SSet.{u}} {P Q : SimplicialPresheaf B}
    (m : GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) P Q) :
    ParameterFamily K P Q where
  app x := MonoidalClosed.uncurry (m.app (op x))
  naturality x y {_} h v k := by
    have hh := congrArg (fun f ↦ MonoidalClosed.uncurry f) (m.naturality (op y) (op x))
    simp only [MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.comp_eq, MonoidalClosed.uncurry_curry, MonoidalClosed.compTranspose] at hh
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hh _) ⟨v, k, h⟩

private def parameterFamilyEquivGraded {B : SmallSimplicialCategory.{u}}
    (K : SSet.{u}) (P Q : SimplicialPresheaf B) :
    ParameterFamily K P Q ≃ GradedNatTrans ((Center.ofBraided SSet.{u}).obj K) P Q where
  toFun := toGradedNatTrans
  invFun := fromGradedNatTrans
  left_inv _ := by
    apply ParameterFamily.ext
    funext x
    exact MonoidalClosed.uncurry_curry _
  right_inv _ := by
    apply GradedNatTrans.ext
    funext x
    exact MonoidalClosed.curry_uncurry _

private def restrictParameterFamily {B : SmallSimplicialCategory.{u}}
    {K L : SSet.{u}} {P Q : SimplicialPresheaf B} (f : L ⟶ K) (m : ParameterFamily K P Q) :
    ParameterFamily L P Q where
  app x := P.value x ◁ f ≫ m.app x
  naturality x y {_} g v k := m.naturality x y g v (f.app _ k)

private theorem toGradedNatTrans_restrict {B : SmallSimplicialCategory.{u}}
    {K L : SSet.{u}} {P Q : SimplicialPresheaf B} (f : L ⟶ K) (m : ParameterFamily K P Q) :
    toGradedNatTrans (restrictParameterFamily f m) =
      (enrichedNatTransYoneda P Q).map f.op (toGradedNatTrans m) := by
  apply GradedNatTrans.ext
  funext x
  change MonoidalClosed.curry (P.value x.unop ◁ f ≫ m.app x.unop) =
    f ≫ MonoidalClosed.curry (m.app x.unop)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry]

private def evalRepresentableParameter {B : SmallSimplicialCategory.{u}}
    {a b : B} {K : SSet.{u}}
    (m : ParameterFamily K (representablePresheaf B a) (representablePresheaf B b)) :
    K ⟶ (a ⟶[SSet.{u}] b) where
  app d := ↾fun k ↦ (m.app a).app d ((eId SSet.{u} a).app d PUnit.unit, k)
  naturality {d e} f := by
    ext k
    change (m.app a).app e ((eId SSet.{u} a).app e PUnit.unit, K.map f k) =
      (a ⟶[SSet.{u}] b).map f ((m.app a).app d ((eId SSet.{u} a).app d PUnit.unit, k))
    rw [← eId_naturality_app a f]
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      ((m.app a).naturality f) ((eId SSet.{u} a).app d PUnit.unit, k)

private def representableParameterOfHom {B : SmallSimplicialCategory.{u}}
    {a b : B} {K : SSet.{u}} (f : K ⟶ (a ⟶[SSet.{u}] b)) :
    ParameterFamily K (representablePresheaf B a) (representablePresheaf B b) where
  app x :=
    { app d := ↾fun hk ↦ (eComp SSet.{u} x a b).app d (hk.1, f.app d hk.2)
      naturality {d e} u := by
        ext ⟨h, k⟩
        change (eComp SSet.{u} x a b).app e ((x ⟶[SSet.{u}] a).map u h, f.app e (K.map u k)) =
          (x ⟶[SSet.{u}] b).map u ((eComp SSet.{u} x a b).app d (h, f.app d k))
        rw [eComp_naturality_app]
        exact congrArg (fun q ↦ (eComp SSet.{u} x a b).app e ((x ⟶[SSet.{u}] a).map u h, q))
          (ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) (f.naturality u) k) }
  naturality x y {d} g h k := by
    change (eComp SSet.{u} x a b).app d
        (((representablePresheaf B a).action x y).app d (g, h), f.app d k) =
      ((representablePresheaf B b).action x y).app d
        (g, (eComp SSet.{u} y a b).app d (h, f.app d k))
    rw [representablePresheaf_action, representablePresheaf_action]
    exact eComp_assoc_app x y a b g h (f.app d k)

private def representableParameterEquiv {B : SmallSimplicialCategory.{u}}
    (a b : B) (K : SSet.{u}) :
    ParameterFamily K (representablePresheaf B a) (representablePresheaf B b) ≃
      (K ⟶ (a ⟶[SSet.{u}] b)) where
  toFun := evalRepresentableParameter
  invFun := representableParameterOfHom
  left_inv m := by
    apply ParameterFamily.ext
    funext x
    ext d ⟨h, k⟩
    have hnat := m.naturality x a h ((eId SSet.{u} a).app d PUnit.unit) k
    rw [representablePresheaf_action, representablePresheaf_action] at hnat
    change (m.app x).app d ((eComp SSet.{u} x a a).app d (h, (eId SSet.{u} a).app d PUnit.unit), k) =
      _ at hnat
    rw [eComp_id_app] at hnat
    exact hnat.symm
  right_inv f := by
    ext d k
    exact eId_comp_app a b (f.app d k)

/-- All-degree enriched Yoneda equivalence on Mathlib's `enrichedNatTransYoneda` for two
representable simplicial presheaves. -/
def representableGradedNatTransEquiv (B : SmallSimplicialCategory.{u}) (a b : B) (K : SSet.{u}) :
    (enrichedNatTransYoneda (representablePresheaf B a) (representablePresheaf B b)).obj (op K) ≃
      (K ⟶ (a ⟶[SSet.{u}] b)) :=
  (parameterFamilyEquivGraded K _ _).symm.trans (representableParameterEquiv a b K)

/-- Natural isomorphism identifying Mathlib's `enrichedNatTransYoneda` on two representable
simplicial presheaves with the representable presheaf `yoneda.obj (a ⟶[SSet.{u}] b)`. -/
def representableEnrichedNatTransYonedaIso (B : SmallSimplicialCategory.{u}) (a b : B) :
    enrichedNatTransYoneda (representablePresheaf B a) (representablePresheaf B b) ≅
      yoneda.obj (a ⟶[SSet.{u}] b) :=
  (NatIso.ofComponents (fun K ↦ (representableGradedNatTransEquiv B a b K.unop).symm.toIso) (by
    intro K L f
    apply ConcreteCategory.hom_ext
    intro t
    change toGradedNatTrans (representableParameterOfHom (f.unop ≫ t)) =
      (enrichedNatTransYoneda (representablePresheaf B a) (representablePresheaf B b)).map f
        (toGradedNatTrans (representableParameterOfHom t))
    refine Eq.trans ?_ (toGradedNatTrans_restrict f.unop (representableParameterOfHom t))
    apply congrArg toGradedNatTrans
    apply ParameterFamily.ext
    funext x
    ext d ⟨h, k⟩
    rfl)).symm

/-- Natural isomorphism exhibiting the mounted Book equalizer `diagramEnrichedHom P Q` as
representing Mathlib's `enrichedNatTransYoneda P Q`. -/
def diagramEnrichedHomRepresents (B : SmallSimplicialCategory.{u})
    (P Q : SimplicialPresheaf B) :
    yoneda.obj (diagramEnrichedHom P Q) ≅ enrichedNatTransYoneda P Q :=
  NatIso.ofComponents (fun K ↦ (diagramEnrichedHomEquiv P Q K.unop).toIso) (by
    intro K L f
    apply ConcreteCategory.hom_ext
    intro t
    apply GradedNatTrans.ext
    funext x
    change (diagramEnrichedHomEquiv P Q L.unop (f.unop ≫ t)).app x =
      f.unop ≫ (diagramEnrichedHomEquiv P Q K.unop t).app x
    rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, Category.assoc])

/-- **All-degree enriched Yoneda isomorphism in `SSet.{u}`** identifying the mounted Book end
`diagramEnrichedHom (representablePresheaf B a) (representablePresheaf B b)` with the original
hom simplicial set `a ⟶[SSet.{u}] b`. -/
def representableDiagramEnrichedHomIso (B : SmallSimplicialCategory.{u}) (a b : B) :
    diagramEnrichedHom (representablePresheaf B a) (representablePresheaf B b) ≅
      (a ⟶[SSet.{u}] b) :=
  yoneda.preimageIso
    (diagramEnrichedHomRepresents B (representablePresheaf B a) (representablePresheaf B b) ≪≫
      representableEnrichedNatTransYonedaIso B a b)

/-- Extensionality for morphisms into the mounted Book end `diagramEnrichedHom P Q`. -/
theorem diagramEnrichedHom_ext {B : SmallSimplicialCategory.{u}}
    {P Q : SimplicialPresheaf B} {K : SSet.{u}}
    {f g : K ⟶ diagramEnrichedHom P Q}
    (h : ∀ x : B, f ≫ diagramEnrichedHomProjection P Q (op x) =
      g ≫ diagramEnrichedHomProjection P Q (op x)) : f = g := by
  apply (diagramEnrichedHomEquiv P Q K).injective
  apply GradedNatTrans.ext
  funext x
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app]
  exact h x.unop

/-- The `x`-component projection of `(representableDiagramEnrichedHomIso B a b).inv` is the
curried original enriched composition `MonoidalClosed.curry (eComp SSet.{u} x a b)`. -/
theorem representableDiagramEnrichedHomIso_inv_projection
    (B : SmallSimplicialCategory.{u}) (a b x : B) :
    (representableDiagramEnrichedHomIso B a b).inv ≫
        diagramEnrichedHomProjection (representablePresheaf B a) (representablePresheaf B b)
          (op x) =
      MonoidalClosed.curry (eComp SSet.{u} x a b) := by
  let Y :=
    diagramEnrichedHomRepresents B (representablePresheaf B a) (representablePresheaf B b) ≪≫
      representableEnrichedNatTransYonedaIso B a b
  have hf : yoneda.map (representableDiagramEnrichedHomIso B a b).inv = Y.inv :=
    Functor.map_preimage _ _
  have ev := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app hf (op (a ⟶[SSet.{u}] b))) (𝟙 (a ⟶[SSet.{u}] b))
  change 𝟙 _ ≫ (representableDiagramEnrichedHomIso B a b).inv = _ at ev
  rw [Category.id_comp] at ev
  let m := toGradedNatTrans (representableParameterOfHom (B := B) (𝟙 (a ⟶[SSet.{u}] b)))
  change (representableDiagramEnrichedHomIso B a b).inv =
    (diagramEnrichedHomEquiv (representablePresheaf B a) (representablePresheaf B b) _).symm m
    at ev
  rw [ev, ← diagramEnrichedHomEquiv_app, Equiv.apply_symm_apply]
  change MonoidalClosed.curry _ = MonoidalClosed.curry _
  congr 1

/-! ### Section 2: Identity and composition compatibility on `diagramEnrichedHom` -/

/-- The identity morphism `𝟙_ SSet.{u} ⟶ diagramEnrichedHom P P` on the mounted Book end,
projecting at every `x : B` to `eId SSet.{u} (P.value x)`. -/
def diagramEnrichedId (B : SmallSimplicialCategory.{u}) (P : SimplicialPresheaf B) :
    𝟙_ SSet.{u} ⟶ diagramEnrichedHom P P :=
  (diagramEnrichedHomEquiv P P (𝟙_ SSet.{u})).symm
    { app := fun x ↦ eId SSet.{u} (P.obj x)
      naturality := fun x y ↦ by
        apply MonoidalClosed.uncurry_injective
        simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
          MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.comp_eq, MonoidalClosed.id_eq,
          MonoidalClosed.compTranspose]
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨v, ⟨⟩, g⟩
        change ((ihom.ev (P.value y.unop)).app (P.value y.unop)).app d
            ⟨((ihom.ev (P.value x.unop)).app (P.value y.unop)).app d
              ⟨v, (P.map x y).app d g⟩,
              (MonoidalClosed.curry (ρ_ (P.value y.unop)).hom).app d PUnit.unit⟩ =
          ((ihom.ev (P.value x.unop)).app (P.value y.unop)).app d
            ⟨((ihom.ev (P.value x.unop)).app (P.value x.unop)).app d
              ⟨v, (MonoidalClosed.curry (ρ_ (P.value x.unop)).hom).app d PUnit.unit⟩,
              (P.map x y).app d g⟩
        rw [ev_curry_app, ev_curry_app]
        rfl }

/-- Component projection of `diagramEnrichedId`. -/
@[simp]
theorem diagramEnrichedId_projection (B : SmallSimplicialCategory.{u})
    (P : SimplicialPresheaf B) (x : B) :
    diagramEnrichedId B P ≫ diagramEnrichedHomProjection P P (op x) =
      eId SSet.{u} (P.value x) := by
  rw [← diagramEnrichedHomEquiv_app, diagramEnrichedId, Equiv.apply_symm_apply]

/-- Componentwise vertical composition on the mounted Book end `diagramEnrichedHom`. -/
def diagramEnrichedComp (B : SmallSimplicialCategory.{u}) (P Q R : SimplicialPresheaf B) :
    diagramEnrichedHom P Q ⊗ diagramEnrichedHom Q R ⟶ diagramEnrichedHom P R :=
  (diagramEnrichedHomEquiv P R (diagramEnrichedHom P Q ⊗ diagramEnrichedHom Q R)).symm
    { app := fun x ↦
        (diagramEnrichedHomProjection P Q x ⊗ₘ diagramEnrichedHomProjection Q R x) ≫
          eComp SSet.{u} (P.obj x) (Q.obj x) (R.obj x)
      naturality := fun x y ↦ by
        let fPQ := fromGradedNatTrans (diagramEnrichedHomEquiv P Q _ (𝟙 (diagramEnrichedHom P Q)))
        let fQR := fromGradedNatTrans (diagramEnrichedHomEquiv Q R _ (𝟙 (diagramEnrichedHom Q R)))
        apply MonoidalClosed.uncurry_injective
        simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.enrichedCategorySelf_comp,
          MonoidalClosed.comp_eq, MonoidalClosed.compTranspose]
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        rintro ⟨v, ⟨s, t⟩, g⟩
        have hProjPQ (a : B) :
            diagramEnrichedHomProjection P Q (op a) = MonoidalClosed.curry (fPQ.app a) := by
          simp [fPQ, fromGradedNatTrans, diagramEnrichedHomEquiv_app]
        have hProjQR (a : B) :
            diagramEnrichedHomProjection Q R (op a) = MonoidalClosed.curry (fQR.app a) := by
          simp [fQR, fromGradedNatTrans, diagramEnrichedHomEquiv_app]
        have hPQ : ∀ (a : B) (u : (P.value a).obj d),
            ((ihom.ev (P.value a)).app (Q.value a)).app d
              ⟨u, (diagramEnrichedHomProjection P Q (op a)).app d s⟩ =
              (fPQ.app a).app d (u, s) := fun a u ↦ by
          rw [hProjPQ a]
          exact ev_curry_app (fPQ.app a) u s
        have hQR : ∀ (a : B) (u : (Q.value a).obj d),
            ((ihom.ev (Q.value a)).app (R.value a)).app d
              ⟨u, (diagramEnrichedHomProjection Q R (op a)).app d t⟩ =
              (fQR.app a).app d (u, t) := fun a u ↦ by
          rw [hProjQR a]
          exact ev_curry_app (fQR.app a) u t
        change ((ihom.ev (Q.value y.unop)).app (R.value y.unop)).app d
            ⟨((ihom.ev (P.value y.unop)).app (Q.value y.unop)).app d
              ⟨(P.action y.unop x.unop).app d ⟨g, v⟩,
                (diagramEnrichedHomProjection P Q y).app d s⟩,
              (diagramEnrichedHomProjection Q R y).app d t⟩ =
          (R.action y.unop x.unop).app d
            ⟨g, ((ihom.ev (Q.value x.unop)).app (R.value x.unop)).app d
              ⟨((ihom.ev (P.value x.unop)).app (Q.value x.unop)).app d
                ⟨v, (diagramEnrichedHomProjection P Q x).app d s⟩,
                (diagramEnrichedHomProjection Q R x).app d t⟩⟩
        rw [hPQ y.unop, hQR y.unop, hPQ x.unop, hQR x.unop,
          fPQ.naturality y.unop x.unop g v s, fQR.naturality y.unop x.unop g _ t] }

/-- Component projection of `diagramEnrichedComp`. -/
@[simp]
theorem diagramEnrichedComp_projection (B : SmallSimplicialCategory.{u})
    (P Q R : SimplicialPresheaf B) (x : B) :
    diagramEnrichedComp B P Q R ≫ diagramEnrichedHomProjection P R (op x) =
      (diagramEnrichedHomProjection P Q (op x) ⊗ₘ diagramEnrichedHomProjection Q R (op x)) ≫
        eComp SSet.{u} (P.value x) (Q.value x) (R.value x) := by
  rw [← diagramEnrichedHomEquiv_app, diagramEnrichedComp, Equiv.apply_symm_apply]

/-- The all-degree enriched Yoneda map preserves identities on `diagramEnrichedHom`. -/
theorem representableDiagramEnrichedHomIso_inv_id
    (B : SmallSimplicialCategory.{u}) (a : B) :
    eId SSet.{u} a ≫ (representableDiagramEnrichedHomIso B a a).inv =
      diagramEnrichedId B (representablePresheaf B a) := by
  apply diagramEnrichedHom_ext
  intro x
  rw [Category.assoc, representableDiagramEnrichedHomIso_inv_projection,
    diagramEnrichedId_projection]
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, ⟨⟩⟩
  exact eComp_id_app x a f

/-- The all-degree enriched Yoneda map preserves enriched composition on `diagramEnrichedHom`. -/
theorem representableDiagramEnrichedHomIso_inv_comp
    (B : SmallSimplicialCategory.{u}) (a b c : B) :
    eComp SSet.{u} a b c ≫ (representableDiagramEnrichedHomIso B a c).inv =
      ((representableDiagramEnrichedHomIso B a b).inv ⊗ₘ
          (representableDiagramEnrichedHomIso B b c).inv) ≫
        diagramEnrichedComp B (representablePresheaf B a)
          (representablePresheaf B b) (representablePresheaf B c) := by
  apply diagramEnrichedHom_ext
  intro x
  rw [Category.assoc, representableDiagramEnrichedHomIso_inv_projection, Category.assoc,
    diagramEnrichedComp_projection, tensorHom_comp_tensorHom_assoc,
    representableDiagramEnrichedHomIso_inv_projection B a b x,
    representableDiagramEnrichedHomIso_inv_projection B b c x]
  apply MonoidalClosed.uncurry_injective
  simp only [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.enrichedCategorySelf_comp, MonoidalClosed.comp_eq, MonoidalClosed.compTranspose]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f, g⟩
  change (eComp SSet.{u} x a c).app d (h, (eComp SSet.{u} a b c).app d (f, g)) =
    ((ihom.ev (x ⟶[SSet.{u}] b)).app (x ⟶[SSet.{u}] c)).app d
      (((ihom.ev (x ⟶[SSet.{u}] a)).app (x ⟶[SSet.{u}] b)).app d
          (h, (MonoidalClosed.curry (eComp SSet.{u} x a b)).app d f),
        (MonoidalClosed.curry (eComp SSet.{u} x b c)).app d g)
  rw [ev_curry_app, ev_curry_app]
  exact (eComp_assoc_app x a b c h f g).symm

/-! ### Section 3: Projective cofibrancy and fibrancy of representable diagrams -/

/-- The Yoneda transformation `representableDiagram B a ⟶ F` generated by a point
`s : 𝟙_ SSet.{u} ⟶ F.presheaf.value a`. -/
@[expose] def fromRepresentablePoint {B : SmallSimplicialCategory.{u}} {a : B}
    (F : SimplicialPresheafDiagram B) (s : 𝟙_ SSet.{u} ⟶ F.presheaf.value a) :
    representableDiagram B a ⟶ F :=
  SimplicialPresheaf.Transformation.ofAction
    (fun x ↦ (ρ_ (x ⟶[SSet.{u}] a)).inv ≫ (x ⟶[SSet.{u}] a) ◁ s ≫ F.presheaf.action x a)
    (fun x y ↦ by
      rw [representablePresheaf_action]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      rintro ⟨g, h⟩
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (F.presheaf.action_comp x y a) d) ⟨g, h, s.app _ PUnit.unit⟩)

/-- Component evaluation formula for `fromRepresentablePoint`. -/
theorem fromRepresentablePoint_component_app {B : SmallSimplicialCategory.{u}} {a : B}
    (F : SimplicialPresheafDiagram B) (s : 𝟙_ SSet.{u} ⟶ F.presheaf.value a)
    (x : B) (d : SimplexCategoryᵒᵖ) (g : (x ⟶[SSet.{u}] a).obj d) :
    (component (fromRepresentablePoint F s) x).app d g =
      (F.presheaf.action x a).app d (g, s.app d PUnit.unit) := by
  change (SimplicialPresheaf.Transformation.mapValue _ _).app _ _ = _
  simp only [fromRepresentablePoint, SimplicialPresheaf.Transformation.mapValue_ofAction]
  rfl

/-- Degree-zero Yoneda equivalence `(representableDiagram B a ⟶ F) ≃ (𝟙_ SSet.{u} ⟶ F(a))`
in `SimplicialPresheafDiagram B`. -/
def representableDiagramHomEquiv {B : SmallSimplicialCategory.{u}} (a : B)
    (F : SimplicialPresheafDiagram B) :
    (representableDiagram B a ⟶ F) ≃ (𝟙_ SSet.{u} ⟶ F.presheaf.value a) where
  toFun f := eId SSet.{u} a ≫ component f a
  invFun s := fromRepresentablePoint F s
  left_inv f := by
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro k
    rw [fromRepresentablePoint_component_app]
    have hnatf := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (SimplicialPresheaf.Transformation.action_naturality f x a) d)
      (k, (eId SSet.{u} a).app d PUnit.unit)
    rw [representablePresheaf_action] at hnatf
    change (component f x).app d
        ((eComp SSet.{u} x a a).app d (k, (eId SSet.{u} a).app d PUnit.unit)) = _ at hnatf
    rw [eComp_id_app] at hnatf
    exact hnatf.symm
  right_inv s := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro ⟨⟩
    change (component (fromRepresentablePoint F s) a).app d ((eId SSet.{u} a).app d PUnit.unit) = _
    rw [fromRepresentablePoint_component_app]
    exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
      (NatTrans.congr_app (F.presheaf.action_id a) d) (s.app d PUnit.unit)

/-- Lifting a morphism `f : representableDiagram B a ⟶ F` across any `p : E ⟶ F` whose
`a`-component has RLP against all simplicial monomorphisms. -/
theorem representableDiagram_extension {B : SmallSimplicialCategory.{u}} {a : B}
    {E F : SimplicialPresheafDiagram B} (p : E ⟶ F)
    (hp : ∀ {X Y : SSet.{u}} (j : X ⟶ Y), Mono j → HasLiftingProperty j (component p a))
    (f : representableDiagram B a ⟶ F) :
    ∃ g : representableDiagram B a ⟶ E, g ≫ p = f := by
  let s := eId SSet.{u} a ≫ component f a
  let t : ⊥_ SSet.{u} ⟶ 𝟙_ SSet.{u} := initial.to _
  let sq : CommSq (initial.to (E.presheaf.value a)) t (component p a) s := ⟨initial.hom_ext _ _⟩
  let v : ⊥_ SSet.{u} ⟶ (Functor.const _).obj PEmpty.{u + 1} := initial.to _
  have ht : Mono t := ⟨fun {_} g _ _ ↦ SSet.hom_ext fun d ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ (v.app d (g.app d x)).elim⟩
  let : HasLiftingProperty t (component p a) := hp t ht
  let e := sq.lift
  refine ⟨fromRepresentablePoint E e, ?_⟩
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro k
  have hnat := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (SimplicialPresheaf.Transformation.action_naturality p x a) d)
    (k, e.app d PUnit.unit)
  have hnatf := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app (SimplicialPresheaf.Transformation.action_naturality f x a) d)
    (k, (eId SSet.{u} a).app d PUnit.unit)
  have hcomp := ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T)
    (NatTrans.congr_app sq.fac_right d) PUnit.unit
  rw [component_comp]
  change (component p x).app d ((component (fromRepresentablePoint E e) x).app d k) = _
  rw [fromRepresentablePoint_component_app]
  change (component p x).app d ((E.presheaf.action x a).app d (k, e.app d PUnit.unit)) =
    (F.presheaf.action x a).app d (k, (component p a).app d (e.app d PUnit.unit)) at hnat
  rw [hnat]
  change (component p a).app d (e.app d PUnit.unit) =
    (component f a).app d ((eId SSet.{u} a).app d PUnit.unit) at hcomp
  rw [hcomp]
  rw [representablePresheaf_action] at hnatf
  change (component f x).app d
      ((eComp SSet.{u} x a a).app d (k, (eId SSet.{u} a).app d PUnit.unit)) = _ at hnatf
  rw [eComp_id_app] at hnatf
  exact hnatf.symm

/-- Left lifting property of the unique map from any initial diagram to `representableDiagram B a`
against maps whose `a`-component is a trivial Kan fibration. -/
theorem representableDiagram_llp {B : SmallSimplicialCategory.{u}} (a : B)
    {I : SimplicialPresheafDiagram B} (init : IsInitial I)
    {E F : SimplicialPresheafDiagram B} (p : E ⟶ F)
    (hp : ∀ {X Y : SSet.{u}} (j : X ⟶ Y), Mono j → HasLiftingProperty j (component p a)) :
    HasLiftingProperty (init.to (representableDiagram B a)) p where
  sq_hasLift {f g} _ := by
    obtain ⟨l, hl⟩ := representableDiagram_extension p hp g
    exact CommSq.HasLift.mk' ⟨l, init.hom_ext _ _, hl⟩

/-- The unique morphism from the initial diagram to `representableDiagram B a` is a projective
cofibration in `SimplicialPresheafDiagram B`. -/
theorem projectiveCofibrations_initial_to_representableDiagram
    (B : SmallSimplicialCategory.{u}) (a : B) :
    SimplicialPresheafDiagram.projectiveCofibrations B (initial.to (representableDiagram B a)) :=
  fun _ _ p hp ↦ representableDiagram_llp a initialIsInitial p fun j hj ↦ hp a j hj

/-- In the mounted projective Kan–Quillen model structure on `SimplicialPresheafDiagram B`, every
representable diagram `representableDiagram B a` is cofibrant. -/
theorem isCofibrant_representableDiagram_of_projectiveModel
    (B : SmallSimplicialCategory.{u}) [ModelCategory (SimplicialPresheafDiagram B)]
    (hC : cofibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveCofibrations B) (a : B) :
    IsCofibrant (representableDiagram B a) := by
  rw [isCofibrant_iff_of_isInitial (initial.to _) initialIsInitial, cofibration_iff, hC]
  exact projectiveCofibrations_initial_to_representableDiagram B a

/-- In the mounted projective Kan–Quillen model structure on `SimplicialPresheafDiagram B`,
`representableDiagram B a` is fibrant if and only if every hom simplicial set `x ⟶[SSet.{u}] a`
is a Kan complex. -/
theorem isFibrant_representableDiagram_iff_of_projectiveModel
    (B : SmallSimplicialCategory.{u}) [ModelCategory (SimplicialPresheafDiagram B)]
    (hF : fibrations (SimplicialPresheafDiagram B) =
      SimplicialPresheafDiagram.projectiveFibrations B) (a : B) :
    IsFibrant (representableDiagram B a) ↔ ∀ x : B, (x ⟶[SSet.{u}] a).KanComplex :=
  isFibrant_iff_kanComplex B hF (representableDiagram B a)

end

end HigherToposTheory.EnrichedPresheafEmbedding
