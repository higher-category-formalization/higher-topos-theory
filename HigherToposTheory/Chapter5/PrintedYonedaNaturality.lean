module

public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CylinderSpan
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import HigherToposTheory.Chapter1.GeometricKanComparison
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-!
# Naturality of the printed Yoneda embedding

For any map `f : A ⟶ B` of simplicial sets, functoriality of the
realization–singular construction `RS(f) : RS(A) ⟶ RS(B)` induces an enriched
natural transformation between the two-variable Hom functors into `KanCat`.
Passing through the enriched identity collage yields an explicit simplicial
homotopy from `printedYonedaEmbedding A` to
`ulift.map f ≫ printedYonedaEmbedding B ≫ (pre (ulift.map f.op)).app spaces`,
whose component at `(a, b)` is the ordinary edge `RS(f).map a b`.

When `f` is a fully faithful functor between quasicategories, every component
is a geometric weak equivalence of Kan complexes, hence an equivalence in
`spaces`, so the two maps are homotopic in the functor quasicategory.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift comp_lift_assoc)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private local instance (priority := 2000) instEnrichedSSetPrintedYonedaNaturality :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

/-- The ordinary coherent-nerve edge in `spaces.{u}` associated to a morphism of Kan complexes. -/
def kanOrdinaryEdge {X Y : KanCat.{u}} (g : X ⟶ Y) :
    spaces.{u}.Edge (spaces.ofKan X) (spaces.ofKan Y) where
  edge := (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ g)
  src_eq := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl
  tgt_eq := by
    apply spaces.vertexEquiv.injective
    rw [spaces.vertexEquiv_ofKan]
    rfl

/-- The interval map in `spaces.{u}` represented by a morphism of Kan complexes. -/
abbrev kanOrdinaryIntervalEdge {X Y : KanCat.{u}} (g : X ⟶ Y) :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  SSet.yonedaEquiv.symm (kanOrdinaryEdge g).edge

/-- A geometric weak equivalence of Kan complexes defines an isomorphism in
`spaces.HomotopyCategory`. -/
theorem isIso_homMk_kanOrdinaryEdge {X Y : KanCat.{u}} (g : X ⟶ Y)
    (hg : simplicialGeometricWeakEquivalences g.hom) :
    IsIso (SSet.HomotopyCategory.homMk (kanOrdinaryEdge g)) :=
  kanOrdinaryEdge_isIso g hg

/-- Naturality condition for an enriched natural transformation between two
`KanCat`-valued enriched functors on `D`. -/
@[expose] def KanNatTransCond {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) : Prop :=
  ∀ x y : D,
    (F.map x y ⊗ₘ eHomEquiv SSet.{u} (α y)) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (G.obj y) =
    (β_ (x ⟶[SSet.{u}] y) (𝟙_ SSet.{u})).hom ≫
      (eHomEquiv SSet.{u} (α x) ⊗ₘ G.map x y) ≫ eComp SSet.{u} (F.obj x) (G.obj x) (G.obj y)

private abbrev markedHomMap' {C D : Type*}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
    (F : EnrichedFunctor SSet.{u} C D) {a b : C} {c d : D}
    (ha : F.obj a = c) (hb : F.obj b = d) :
    (a ⟶[SSet.{u}] b) ⟶ (c ⟶[SSet.{u}] d) :=
  F.map a b ≫ eqToHom (by rw [ha, hb])

private theorem markedHomMap'_comp {C D E : Type*}
    [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]
    (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E)
    {a b : C} {c d : D} (ha : F.obj a = c) (hb : F.obj b = d) :
    markedHomMap' (F.comp SSet.{u} G) (congrArg G.obj ha) (congrArg G.obj hb) =
      markedHomMap' F ha hb ≫ G.map c d := by
  cases ha
  cases hb
  change ((F.map a b ≫ G.map _ _) ≫ 𝟙 _) = (F.map a b ≫ 𝟙 _) ≫ G.map _ _
  rw [Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
private theorem intervalLabel_ext' {D : Type*} [EnrichedCategory SSet.{u} D]
    {F G : EnrichedFunctor SSet.{u} (cosimplicialThickening.{u}.obj ⦋1⦌) D}
    (h₀ : F.obj coherentIntervalSource = G.obj coherentIntervalSource)
    (h₁ : F.obj coherentIntervalTarget = G.obj coherentIntervalTarget)
    (h : markedHomMap' F h₀ h₁ = G.map coherentIntervalSource coherentIntervalTarget) : F = G := by
  let shape := intervalMarkedShape.{u}
  have ho (x : cosimplicialThickening.{u}.obj ⦋1⦌) : F.obj x = G.obj x := by
    rcases shape.cover x with rfl | rfl
    · exact h₀
    · exact h₁
  have diag (x : cosimplicialThickening.{u}.obj ⦋1⦌) :
      markedHomMap' F (ho x) (ho x) = G.map x x := by
    have transportId {a b : D} (e : a = b) : eId SSet.{u} a ≫
        (eqToHom (by rw [e]) : (a ⟶[SSet.{u}] a) ⟶ (b ⟶[SSet.{u}] b)) = eId SSet.{u} b := by
      subst b
      exact Category.comp_id _
    have hh : eId SSet.{u} x ≫ markedHomMap' F (ho x) (ho x) = eId SSet.{u} x ≫ G.map x x := by
      rw [markedHomMap', ← Category.assoc, F.map_id, G.map_id]
      exact transportId (ho x)
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rw [shape.endo_eq x (d := d.unop.len) a]
    exact ConcreteCategory.congr_hom (congr_app hh d) PUnit.unit
  refine EnrichedFunctor.ext SSet.{u} ho fun x y ↦ ?_
  rcases shape.cover x with rfl | rfl <;> rcases shape.cover y with rfl | rfl
  · exact diag _
  · exact h
  · apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    exact fun a ↦ ((shape.back d.unop.len).false a).elim
  · exact diag _

set_option backward.isDefEq.respectTransparency false in
/-- The `GradedNatTrans` data encoding an enriched natural transformation
between two enriched functors into `KanCat.{u}`. -/
def kanGradedNatTrans {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) F
      ((show D ⟶ D from 𝟙 D).comp SSet.{u} G) where
  app x := eHomEquiv SSet.{u} (α x)
  naturality x y := by
    rw [Center.tensorUnit_β]
    have h := hnat x y
    change (β_ (𝟙_ SSet.{u}) (x ⟶[SSet.{u}] y)).hom ≫
      (F.map x y ⊗ₘ eHomEquiv SSet.{u} (α y)) ≫ eComp SSet.{u} (F.obj x) (F.obj y) (G.obj y) =
      (eHomEquiv SSet.{u} (α x) ⊗ₘ (𝟙 _ ≫ G.map x y)) ≫ eComp SSet.{u} (F.obj x) (G.obj x) (G.obj y)
    rw [Category.id_comp, h, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]

/-- The simplicial prism in `spaces.{u}` associated to an enriched natural transformation
between two `KanCat`-valued enriched functors on `D`. -/
def enrichedKanPrism {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj D) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
  (liftCylinderIso.{u, u + 1} (simplicialNerveFunctor.obj D)).inv ≫
    (SSet.uliftFunctor.{u + 1, u}).map (coherentCollageCylinder (𝟙 D)) ≫
    liftedSimplicialNerveMap (SimplicialEnrichedCollage.desc (𝟙 D) F G (kanGradedNatTrans F G α hnat))

set_option backward.isDefEq.respectTransparency false in
/-- The time-zero face of `enrichedKanPrism` is `liftedSimplicialNerveMap F`. -/
theorem enrichedKanPrism_ι₀ {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α) :
    SSet.ι₀ ≫ enrichedKanPrism F G α hnat = liftedSimplicialNerveMap F := by
  rw [enrichedKanPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change (SSet.uliftFunctor.{u + 1, u}).map
      (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder (𝟙 D)) ≫ _ = _
  rw [coherentCollageCylinder_source]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((s.down.map x y ≫ 𝟙 _) ≫ F.map _ _) ≫ 𝟙 _ = s.down.map x y ≫ F.map _ _
  rw [Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The time-one face of `enrichedKanPrism` is `liftedSimplicialNerveMap G`. -/
theorem enrichedKanPrism_ι₁ {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α) :
    SSet.ι₁ ≫ enrichedKanPrism F G α hnat = liftedSimplicialNerveMap G := by
  rw [enrichedKanPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change (SSet.uliftFunctor.{u + 1, u}).map
      (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder (𝟙 D)) ≫ _ = _
  rw [coherentCollageCylinder_target, simplicialNerveFunctor.map_id, Category.id_comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  change ((s.down.map x y ≫ 𝟙 _) ≫ G.map _ _) ≫ 𝟙 _ = s.down.map x y ≫ G.map _ _
  rw [Category.comp_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Over each vertex `x : D`, the vertical edge of `enrichedKanPrism` is the
ordinary edge `kanOrdinaryIntervalEdge (α x)`. -/
theorem enrichedKanPrism_vertical {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α) (x : D) :
    lift (SSet.const (ULift.up ((coherentNerveVertexEquiv D).symm x)))
      (𝟙 (Δ[1] : SSet.{u + 1})) ≫ enrichedKanPrism F G α hnat =
      kanOrdinaryIntervalEdge (α x) := by
  let v := (coherentNerveVertexEquiv D).symm x
  have h : lift (SSet.const (ULift.up v)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (liftCylinderIso.{u, u + 1} (simplicialNerveFunctor.obj D)).inv =
      (uliftStdIso.{u, u + 1} ⦋1⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u}))) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro a
    rfl
  rw [enrichedKanPrism, ← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, coherentCollageCylinder_vertical]
  let I := 𝟙 D
  let a := SimplicialEnrichedCollage.source I x
  let b := SimplicialEnrichedCollage.target I x
  let e := coherentCollageBridge I x
  let descF := SimplicialEnrichedCollage.desc I F G (kanGradedNatTrans F G α hnat)
  let s := SSet.yonedaEquiv e.val
  let t := ordinaryChainSimplex (ComposableArrows.mk₁ (α x))
  have ha : s.obj coherentIntervalSource = a := (coherentNerveEdge_source _).symm.trans e.property.1
  have hb : s.obj coherentIntervalTarget = b := (coherentNerveEdge_target _).symm.trans e.property.2
  have he : coherentIntervalPathIso.hom ≫ homMap s ha hb = SimplicialEnrichedCollage.mixedEdge I x := by
    apply (SSet.unitHomEquiv _).injective
    exact (coherentNerveEdgeEquiv_apply e).symm.trans (coherentNerveEdgeEquiv_coherentCollageBridge I x)
  have hmap : coherentIntervalPathIso.hom ≫ markedHomMap' (s.comp SSet.{u} descF)
      (congrArg descF.obj ha) (congrArg descF.obj hb) = eHomEquiv SSet.{u} (α x) := by
    rw [markedHomMap'_comp s descF ha hb, ← Category.assoc]
    change (coherentIntervalPathIso.hom ≫ homMap s ha hb) ≫ descF.map a b = _
    rw [he]
    exact SimplicialEnrichedCollage.mixedEdge_desc I _ _ _ x
  have hEq : s.comp SSet.{u} descF = t := by
    have h₀ : (s.comp SSet.{u} descF).obj coherentIntervalSource = t.obj coherentIntervalSource :=
      congrArg descF.obj ha
    have h₁ : (s.comp SSet.{u} descF).obj coherentIntervalTarget = t.obj coherentIntervalTarget :=
      congrArg descF.obj hb
    apply intervalLabel_ext' h₀ h₁
    apply (cancel_epi coherentIntervalPathIso.hom).1
    rw [show coherentIntervalPathIso.hom ≫ markedHomMap' (s.comp SSet.{u} descF) h₀ h₁ =
      eHomEquiv SSet.{u} (α x) from hmap]
    rw [ordinaryChainSimplex_map _ _ _ (by decide)]
    change eHomEquiv SSet.{u} (α x) = coherentIntervalPathIso.hom ≫
      CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (α x)
    rw [← Category.assoc]
    have hUnit : coherentIntervalPathIso.hom ≫ CartesianMonoidalCategory.toUnit _ = 𝟙 _ :=
      CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [hUnit, Category.id_comp]
  apply SSet.yonedaEquiv.injective
  simp only [SSet.yonedaEquiv_comp, kanOrdinaryIntervalEdge, kanOrdinaryEdge, Equiv.apply_symm_apply]
  exact hEq

/-- A simplicial homotopy into a quasicategory whose vertical component at every
vertex is an isomorphism witnesses `AreHomotopic`. -/
theorem areHomotopic_of_pointwise_isIso {K C : SSet.{u}} [C.Quasicategory]
    {f g : K ⟶ C} (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (h₀ : SSet.ι₀ ≫ H = f) (h₁ : SSet.ι₁ ≫ H = g)
    (hiso : ∀ x : K _⦋0⦌,
      IsIso (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
        (lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u})) ≫ H))))) :
    AreHomotopic f g := by
  let e : ((ihom K).obj C) _⦋1⦌ := SSet.yonedaEquiv (curry H)
  have endpoint (i : Fin 2) :
      ((ihom K).obj C).δ i e = (functorSimplicialSetVertexEquiv K C).symm
        (lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functionSpaceVertexEquiv_eq_yoneda_curry_fst]
    have hδ : stdSimplex.δ.{u} i = SSet.const (stdSimplex.obj₀Equiv.symm i.rev) := by
      fin_cases i
      · exact stdSimplex.δ_zero_eq_const
      · exact stdSimplex.δ_one_eq_const
    apply congrArg SSet.yonedaEquiv
    rw [hδ, ← curry_natural_left, ← Category.assoc]
    apply congrArg curry
    apply congrArg (· ≫ H)
    apply CartesianMonoidalCategory.hom_ext <;> rfl
  have hEval (a : K _⦋0⦌) :
      curry H ≫ PointwiseIsomorphisms.evaluation K C a =
        lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H := by
    dsimp only [PointwiseIsomorphisms.evaluation]
    rw [comp_lift_assoc, Category.comp_id, SSet.comp_const,
      show lift (SSet.const a) (curry H) = lift (SSet.const a) (𝟙 _) ≫ (K ◁ curry H) by
        rw [CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp],
      Category.assoc, whiskerLeft_curry_ihom_ev_app]
  have hEquiv : IsIso (SSet.HomotopyCategory.homMk (Edge.mk' e)) := by
    rw [PointwiseIsomorphisms.isIso_homMk_iff]
    intro a
    have hedge : ((Edge.mk' e).map (PointwiseIsomorphisms.evaluation K C a)).edge =
        SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H) := by
      rw [Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp, hEval]
    exact isIso_homMk_of_edge_eq
      (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const a) (𝟙 (Δ[1] : SSet.{u})) ≫ H)))
      ((Edge.mk' e).map (PointwiseIsomorphisms.evaluation K C a)) hedge.symm (hiso a)
  refine (areHomotopic_iff_exists_equivalenceEdge f g).2 ⟨e, ?_, ?_, hEquiv⟩
  · exact (endpoint 1).trans (congrArg (functorSimplicialSetVertexEquiv K C).symm h₀)
  · exact (endpoint 0).trans (congrArg (functorSimplicialSetVertexEquiv K C).symm h₁)

set_option backward.isDefEq.respectTransparency false in
/-- Pointwise geometric weak equivalences of `KanCat`-valued enriched functors
induce homotopic lifted coherent-nerve diagrams into `spaces`. -/
theorem areHomotopic_of_enrichedKanNatTrans {D : SmallSimplicialCategory.{u}}
    (F G : EnrichedFunctor SSet.{u} D KanCat.{u})
    (α : ∀ x : D, F.obj x ⟶ G.obj x) (hnat : KanNatTransCond F G α)
    (hα : ∀ x : D, simplicialGeometricWeakEquivalences (α x).hom) :
    AreHomotopic (liftedSimplicialNerveMap F) (liftedSimplicialNerveMap G) := by
  refine areHomotopic_of_pointwise_isIso (enrichedKanPrism F G α hnat)
    (enrichedKanPrism_ι₀ F G α hnat) (enrichedKanPrism_ι₁ F G α hnat) ?_
  intro v
  obtain ⟨v, rfl⟩ := ULift.up_surjective v
  obtain ⟨x, rfl⟩ := (coherentNerveVertexEquiv D).symm.surjective v
  rw [enrichedKanPrism_vertical F G α hnat x]
  have he : SSet.yonedaEquiv (kanOrdinaryIntervalEdge (α x)) = (kanOrdinaryEdge (α x)).edge :=
    Equiv.apply_symm_apply _ _
  exact isIso_homMk_of_edge_eq (kanOrdinaryEdge (α x)) _ he.symm
    (isIso_homMk_kanOrdinaryEdge (α x) (hα x))

/-! ### Naturality of the enriched two-variable Hom -/

/-- The two-variable Hom of `E` pulled back along an enriched functor `F : B ⟶ E`. -/
def pulledTwoVariableHom {B E : SmallSimplicialCategory.{u}}
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E) :
    EnrichedFunctor SSet.{u} (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B)
      KanCat.{u} :=
  (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom F) F).comp SSet.{u}
    (coherentTwoVariableHom E hE)

/-- The natural component of `F : B ⟶ E` on two-variable Homs. -/
def twoVariableHomComponent {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex)
    (F : B ⟶ E) (x : SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B) :
    (coherentTwoVariableHom B hB).obj x ⟶ (pulledTwoVariableHom hE F).obj x :=
  ObjectProperty.homMk (F.map x.1.unop x.2)

set_option backward.isDefEq.respectTransparency false in
theorem twoVariableHomComponent_naturality {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E) :
    KanNatTransCond (coherentTwoVariableHom B hB) (pulledTwoVariableHom hE F)
      (twoVariableHomComponent hB hE F) := by
  intro x y
  let X₀ : SSet.{u} := ((coherentTwoVariableHom B hB).obj x).obj
  let Y₀ : SSet.{u} := ((coherentTwoVariableHom B hB).obj y).obj
  let X₁ : SSet.{u} := ((pulledTwoVariableHom hE F).obj x).obj
  let Y₁ : SSet.{u} := ((pulledTwoVariableHom hE F).obj y).obj
  rw [RelativeNerve.kanComposition, RelativeNerve.kanComposition]
  apply uncurry_injective
  simp only [uncurry_natural_left]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, ⟨f, g⟩, ⟨⟩⟩
  change ((ihom.ev Y₀).app Y₁).app d
      ⟨((ihom.ev X₀).app Y₀).app d
        ⟨h, (MonoidalClosed.curry (homAction x y)).app d (f, g)⟩,
        (MonoidalClosed.curry ((ρ_ Y₀).hom ≫ F.map y.1.unop y.2)).app d PUnit.unit⟩ =
    ((ihom.ev X₁).app Y₁).app d
      ⟨((ihom.ev X₀).app X₁).app d
        ⟨h, (MonoidalClosed.curry ((ρ_ X₀).hom ≫ F.map x.1.unop x.2)).app d PUnit.unit⟩,
        (MonoidalClosed.curry (homAction (B := E)
          (op (F.obj x.1.unop), F.obj x.2) (op (F.obj y.1.unop), F.obj y.2))).app d
          ((F.map y.1.unop x.1.unop).app d f, (F.map x.2 y.2).app d g)⟩
  let x' : SimplicialCategoryProduct.obj (NativeCoherentOpposite.O E) E :=
    (op (F.obj x.1.unop), F.obj x.2)
  let y' : SimplicialCategoryProduct.obj (NativeCoherentOpposite.O E) E :=
    (op (F.obj y.1.unop), F.obj y.2)
  have h1 := eval_curry (A := Y₀) (K := 𝟙_ SSet.{u}) (Y := Y₁)
    ((ρ_ Y₀).hom ≫ F.map y.1.unop y.2) (d := d)
    (((ihom.ev X₀).app Y₀).app d ⟨h, (MonoidalClosed.curry (homAction x y)).app d (f, g)⟩) PUnit.unit
  have h2 := eval_curry (A := X₀) (K := x ⟶[SSet.{u}] y) (Y := Y₀)
    (homAction x y) (d := d) h (f, g)
  have h3 := eval_curry (A := X₀) (K := 𝟙_ SSet.{u}) (Y := X₁)
    ((ρ_ X₀).hom ≫ F.map x.1.unop x.2) (d := d) h PUnit.unit
  have h4 := eval_curry (A := X₁) (K := x' ⟶[SSet.{u}] y') (Y := Y₁)
    (homAction (B := E) x' y') (d := d)
    (((ρ_ X₀).hom ≫ F.map x.1.unop x.2).app d (h, PUnit.unit))
    ((F.map y.1.unop x.1.unop).app d f, (F.map x.2 y.2).app d g)
  have hL : ((ihom.ev Y₀).app Y₁).app d
      ⟨((ihom.ev X₀).app Y₀).app d ⟨h, (MonoidalClosed.curry (homAction x y)).app d (f, g)⟩,
        (MonoidalClosed.curry ((ρ_ Y₀).hom ≫ F.map y.1.unop y.2)).app d PUnit.unit⟩ =
      ((ρ_ Y₀).hom ≫ F.map y.1.unop y.2).app d ((homAction x y).app d (h, (f, g)), PUnit.unit) :=
    h1.trans (congrArg (fun z ↦ ((ρ_ Y₀).hom ≫ F.map y.1.unop y.2).app d (z, PUnit.unit)) h2)
  have hR : ((ihom.ev X₁).app Y₁).app d
      ⟨((ihom.ev X₀).app X₁).app d
          ⟨h, (MonoidalClosed.curry ((ρ_ X₀).hom ≫ F.map x.1.unop x.2)).app d PUnit.unit⟩,
        (MonoidalClosed.curry (homAction (B := E) x' y')).app d
          ((F.map y.1.unop x.1.unop).app d f, (F.map x.2 y.2).app d g)⟩ =
      (homAction (B := E) x' y').app d
        (((ρ_ X₀).hom ≫ F.map x.1.unop x.2).app d (h, PUnit.unit),
          ((F.map y.1.unop x.1.unop).app d f, (F.map x.2 y.2).app d g)) :=
    (congrArg (fun z ↦ ((ihom.ev X₁).app Y₁).app d
      ⟨z, (MonoidalClosed.curry (homAction (B := E) x' y')).app d
        ((F.map y.1.unop x.1.unop).app d f, (F.map x.2 y.2).app d g)⟩) h3).trans h4
  refine hL.trans (Eq.trans ?_ hR.symm)
  change (F.map y.1.unop y.2).app d
      ((eComp SSet.{u} y.1.unop x.1.unop y.2).app d
        (f, (eComp SSet.{u} x.1.unop x.2 y.2).app d (h, g))) =
    (eComp SSet.{u} (F.obj y.1.unop) (F.obj x.1.unop) (F.obj y.2)).app d
      ((F.map y.1.unop x.1.unop).app d f,
        (eComp SSet.{u} (F.obj x.1.unop) (F.obj x.2) (F.obj y.2)).app d
          ((F.map x.1.unop x.2).app d h, (F.map x.2 y.2).app d g))
  have hc₁ : (F.map y.1.unop y.2).app d
      ((eComp SSet.{u} y.1.unop x.1.unop y.2).app d
        (f, (eComp SSet.{u} x.1.unop x.2 y.2).app d (h, g))) =
      (eComp SSet.{u} (F.obj y.1.unop) (F.obj x.1.unop) (F.obj y.2)).app d
        ((F.map y.1.unop x.1.unop).app d f,
          (F.map x.1.unop y.2).app d ((eComp SSet.{u} x.1.unop x.2 y.2).app d (h, g))) :=
    congr($(F.map_comp y.1.unop x.1.unop y.2).app d (f, (eComp SSet.{u} x.1.unop x.2 y.2).app d (h, g)))
  have hc₂ : (F.map x.1.unop y.2).app d ((eComp SSet.{u} x.1.unop x.2 y.2).app d (h, g)) =
      (eComp SSet.{u} (F.obj x.1.unop) (F.obj x.2) (F.obj y.2)).app d
        ((F.map x.1.unop x.2).app d h, (F.map x.2 y.2).app d g) :=
    congr($(F.map_comp x.1.unop x.2 y.2).app d (h, g))
  rw [hc₁, hc₂]

/-- The simplicial prism comparing the two-variable Hom of `B` with that of `E`
pulled back along `F : B ⟶ E`. -/
def twoVariableHomPrism {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E) :
    (SSet.uliftFunctor.{u + 1, u}).obj
      (simplicialNerveFunctor.obj (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B)) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  enrichedKanPrism (coherentTwoVariableHom B hB) (pulledTwoVariableHom hE F)
    (twoVariableHomComponent hB hE F) (twoVariableHomComponent_naturality hB hE F)

theorem twoVariableHomPrism_ι₀ {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E) :
    SSet.ι₀ ≫ twoVariableHomPrism hB hE F =
      liftedSimplicialNerveMap (coherentTwoVariableHom B hB) :=
  enrichedKanPrism_ι₀ ..

theorem twoVariableHomPrism_ι₁ {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E) :
    SSet.ι₁ ≫ twoVariableHomPrism hB hE F =
      liftedSimplicialNerveMap (pulledTwoVariableHom hE F) :=
  enrichedKanPrism_ι₁ ..

theorem twoVariableHomPrism_vertical {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E)
    (x : SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B) :
    lift (SSet.const (ULift.up
        ((coherentNerveVertexEquiv (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O B) B)).symm x)))
      (𝟙 (Δ[1] : SSet.{u + 1})) ≫ twoVariableHomPrism hB hE F =
      kanOrdinaryIntervalEdge (twoVariableHomComponent hB hE F x) :=
  enrichedKanPrism_vertical ..

theorem areHomotopic_twoVariableHom {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex) (F : B ⟶ E)
    (hF : ∀ x y : B, simplicialGeometricWeakEquivalences (F.map x y)) :
    AreHomotopic (liftedSimplicialNerveMap (coherentTwoVariableHom B hB))
      (liftedSimplicialNerveMap (pulledTwoVariableHom hE F)) :=
  areHomotopic_of_enrichedKanNatTrans _ _ _ (twoVariableHomComponent_naturality hB hE F)
    fun x ↦ hF x.1.unop x.2

/-! ### Naturality of `printedYonedaMap` and `printedYonedaEmbedding` -/

/-- The realization–singular enriched functor induced by a map of simplicial sets. -/
abbrev realizationSingularMap {A B : SSet.{u}} (f : A ⟶ B) :
    realizationSingularCategory A ⟶ realizationSingularCategory B :=
  cgSingularEnrichmentFunctor.map (topologicalCoherentRealization.map f)

private abbrev twoVarBase (A : SSet.{u}) :
    A.op ⊗ A ⟶ simplicialNerveFunctor.obj
      (SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (realizationSingularCategory A))
        (realizationSingularCategory A)) :=
  coherentRealizationAdjunction.unit.app (A.op ⊗ A) ≫
    simplicialNerveFunctor.map (printedYonedaProductComparison A ≫
      SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (rsUnit A)) (rsUnit A))

set_option backward.isDefEq.respectTransparency false in
private theorem printedYonedaMap_eq_twoVarBase (A : SSet.{u}) :
    printedYonedaMap A =
      (SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A)) := by
  unfold printedYonedaMap twoVarBase
  rw [Functor.map_comp, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem topUnit_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    f ≫ topUnit B = topUnit A ≫ simplicialNerveFunctor.map (realizationSingularMap f) := by
  exact topologicalCoherentRealizationAdjunction.unit.naturality f

set_option backward.isDefEq.respectTransparency false in
private theorem twoVarBase_π₁ (X : SSet.{u}) :
    twoVarBase X ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
      fst X.op X ≫ opFunctor.map (topUnit X) ≫ (reversedNerveIso (realizationSingularCategory X)).hom := by
  have w : coherentRealizationAdjunction.unit.app (X.op ⊗ X) ≫
      simplicialNerveFunctor.map (coherentRealization.map (fst X.op X)) =
      fst X.op X ≫ coherentRealizationAdjunction.unit.app X.op :=
    (coherentRealizationAdjunction.unit.naturality (fst X.op X)).symm
  unfold twoVarBase printedYonedaProductComparison
  rw [Category.assoc, ← simplicialNerveFunctor.map_comp, Category.assoc,
    SimplicialCategoryProduct.map_π₁, Category.assoc, SimplicialCategoryProduct.map_π₁_assoc,
    coherentRealizationProductComparison_π₁_assoc,
    simplicialNerveFunctor.map_comp, ← Category.assoc, w, Category.assoc, unit_op_eq]

set_option backward.isDefEq.respectTransparency false in
private theorem twoVarBase_π₂ (X : SSet.{u}) :
    twoVarBase X ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) =
      snd X.op X ≫ topUnit X := by
  have w : coherentRealizationAdjunction.unit.app (X.op ⊗ X) ≫
      simplicialNerveFunctor.map (coherentRealization.map (snd X.op X)) =
      snd X.op X ≫ coherentRealizationAdjunction.unit.app X :=
    (coherentRealizationAdjunction.unit.naturality (snd X.op X)).symm
  unfold twoVarBase printedYonedaProductComparison
  rw [Category.assoc, ← simplicialNerveFunctor.map_comp, Category.assoc,
    SimplicialCategoryProduct.map_π₂, Category.assoc, SimplicialCategoryProduct.map_π₂_assoc,
    Category.id_comp, coherentRealizationProductComparison_π₂_assoc,
    simplicialNerveFunctor.map_comp, ← Category.assoc, w, Category.assoc,
    ← topologicalUnit_eq]

private theorem nerve_product_ext {C D : SmallSimplicialCategory.{u}} {X : SSet.{u}}
    {f g : X ⟶ simplicialNerveFunctor.obj (SimplicialCategoryProduct.obj C D)}
    (h₁ : f ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ C D) =
      g ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ C D))
    (h₂ : f ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ C D) =
      g ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ C D)) : f = g := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit C D)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) s)
    (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ d) s)

set_option backward.isDefEq.respectTransparency false in
private theorem twoVarBase_naturality {A B : SSet.{u}} (f : A ⟶ B) :
    (opFunctor.map f ⊗ₘ f) ≫ twoVarBase B =
      twoVarBase A ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.map
        (NativeCoherentOpposite.opHom (realizationSingularMap f)) (realizationSingularMap f)) := by
  let CA := realizationSingularCategory A
  let CB := realizationSingularCategory B
  let F := realizationSingularMap f
  refine nerve_product_ext ?_ ?_
  · rw [Category.assoc, twoVarBase_π₁ B, Category.assoc, ← simplicialNerveFunctor.map_comp,
      SimplicialCategoryProduct.map_π₁, simplicialNerveFunctor.map_comp, ← Category.assoc,
      ← Category.assoc (twoVarBase A), twoVarBase_π₁ A, Category.assoc, Category.assoc,
      Category.assoc (opFunctor.map (topUnit A)), ← reverseNerve_naturality F,
      ← opFunctor.map_comp_assoc, ← topUnit_naturality f, opFunctor.map_comp_assoc,
      CartesianMonoidalCategory.tensorHom_fst_assoc]
  · rw [Category.assoc, twoVarBase_π₂ B, Category.assoc, ← simplicialNerveFunctor.map_comp,
      SimplicialCategoryProduct.map_π₂, simplicialNerveFunctor.map_comp, ← Category.assoc,
      ← Category.assoc (twoVarBase A), twoVarBase_π₂ A, Category.assoc, Category.assoc,
      ← topUnit_naturality f, CartesianMonoidalCategory.tensorHom_snd_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The simplicial prism witnessing naturality of `printedYonedaMap` for any map `f : A ⟶ B`. -/
def printedYonedaMapNaturalityPrism {A B : SSet.{u}} (f : A ⟶ B) :
    (SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  ((SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) ▷ Δ[1]) ≫
    twoVariableHomPrism (rsKan A) (rsKan B) (realizationSingularMap f)

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaMapNaturalityPrism_ι₀ {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₀ ≫ printedYonedaMapNaturalityPrism f = printedYonedaMap A := by
  rw [printedYonedaMapNaturalityPrism, SSet.ι₀_comp_assoc, twoVariableHomPrism_ι₀,
    printedYonedaMap_eq_twoVarBase]

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaMapNaturalityPrism_ι₁ {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.ι₁ ≫ printedYonedaMapNaturalityPrism f =
      (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f ⊗ₘ f) ≫ printedYonedaMap B := by
  rw [printedYonedaMapNaturalityPrism, SSet.ι₁_comp_assoc, twoVariableHomPrism_ι₁,
    printedYonedaMap_eq_twoVarBase B, ← Functor.map_comp_assoc, twoVarBase_naturality,
    Functor.map_comp, Category.assoc]
  rfl

/-- The explicit homotopy witnessing naturality of `printedYonedaEmbedding` for any `f : A ⟶ B`:
`printedYonedaEmbedding A ⟹ ulift.map f ≫ printedYonedaEmbedding B ≫ (pre (ulift.map f.op)).app spaces`. -/
def printedYonedaNaturality {A B : SSet.{u}} (f : A ⟶ B) :
    SSet.Homotopy (printedYonedaEmbedding A)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}) where
  h := curry (((α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
      ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv) ≫
    (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ Δ[1]) ≫
      printedYonedaMapNaturalityPrism f)
  h₀ := by
    change SSet.ι₀ ≫ _ = printedYonedaEmbedding A
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : (((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁
          (SSet.ι₀ : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
            (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ Δ[1])) ≫
        (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
          ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv) ≫
        (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ Δ[1]) =
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, printedYonedaMapNaturalityPrism_ι₀]
    unfold printedYonedaEmbedding
    rw [uncurry_curry]
  h₁ := by
    change SSet.ι₁ ≫ _ = (SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B ≫
      (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : (((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁
          (SSet.ι₁ : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶
            (SSet.uliftFunctor.{u + 1, u}).obj A ⊗ Δ[1])) ≫
        (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
          ((SSet.uliftFunctor.{u + 1, u}).obj A) (Δ[1] : SSet.{u + 1})).inv) ≫
        (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ Δ[1]) =
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, printedYonedaMapNaturalityPrism_ι₁]
    unfold printedYonedaEmbedding
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry,
      ← Category.assoc (Functor.LaxMonoidal.μ _ _ _),
      ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁ _),
      ← MonoidalCategory.tensorHom_def', ← Category.assoc]
    congr 1
    exact (Functor.LaxMonoidal.μ_natural (SSet.uliftFunctor.{u + 1, u}) (opFunctor.map f) f).symm
  rel := ((SSet.Subcomplex.isInitialBot (X := (SSet.uliftFunctor.{u + 1, u}).obj A)).isInitialObj
    (tensorRight (Δ[1] : SSet.{u + 1}))).hom_ext _ _

/-! ### Fully faithful maps and geometric equivalences on `RS(f)` -/

set_option backward.isDefEq.respectTransparency false in
/-- An enriched functor between locally Kan simplicial categories induces geometric
weak equivalences on Homs iff its coherent nerve induces geometric weak equivalences
on Book right mapping spaces. -/
theorem geometric_enrichedMap_iff_rightMappingSpaceMap {B E : SmallSimplicialCategory.{u}}
    (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)
    (hE : ∀ x y : E, (x ⟶[SSet.{u}] y).KanComplex)
    (F : B ⟶ E) (x y : B) :
    simplicialGeometricWeakEquivalences (F.map x y) ↔
      simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (simplicialNerveFunctor.map F)
          ((coherentNerveVertexEquiv B).symm x) ((coherentNerveVertexEquiv B).symm y)) := by
  let : (simplicialNerveFunctor.obj B).Quasicategory := nerve_quasicategory_of_locallyKan B hB
  let : (simplicialNerveFunctor.obj E).Quasicategory := nerve_quasicategory_of_locallyKan E hE
  have hNat := coherentHomToRightMapping_naturality F x y
  have h₁ := coherentHomToRightMapping_geometric x y (hB x y)
  have h₂ := coherentHomToRightMapping_geometric (F.obj x) (F.obj y) (hE _ _)
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hEq : simplicialGeometricWeakEquivalences
        (coherentHomToRightMapping x y ≫ namedRightMap F x y) ↔
      simplicialGeometricWeakEquivalences
        (F.map x y ≫ coherentHomToRightMapping (F.obj x) (F.obj y)) := by rw [hNat]
  rw [MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _ h₁,
    MorphismProperty.postcomp_iff simplicialGeometricWeakEquivalences _ _ h₂] at hEq
  have hNamed : simplicialGeometricWeakEquivalences (namedRightMap F x y) ↔
      simplicialGeometricWeakEquivalences
        (rightMappingSpaceMap (simplicialNerveFunctor.map F)
          ((coherentNerveVertexEquiv B).symm x) ((coherentNerveVertexEquiv B).symm y)) := by
    unfold namedRightMap
    exact MorphismProperty.postcomp_iff simplicialGeometricWeakEquivalences _ _
      (simplicialGeometricWeakEquivalences.of_isIso _)
  exact hEq.symm.trans hNamed

private theorem geometric_bookRightMappingSpaceMap_iff_shared {X Y : SSet.{u}}
    [X.Quasicategory] [Y.Quasicategory] (f : X ⟶ Y) (x y : X _⦋0⦌) :
    simplicialGeometricWeakEquivalences (rightMappingSpaceMap f x y) ↔
      simplicialGeometricWeakEquivalences
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y) := by
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hIso := rightMappingSpaceIso_naturality f x y
  rw [← MorphismProperty.postcomp_iff simplicialGeometricWeakEquivalences _ _
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom), hIso,
    MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _
    (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso x y).hom)]

set_option backward.isDefEq.respectTransparency false in
/-- Every object of `realizationSingularCategory A` is the image of a unique vertex of `A`
under `topUnit A`. -/
private theorem topUnit_surjective_vertices (A : SSet.{u}) (x : realizationSingularCategory A) :
    ∃ a : A _⦋0⦌, (topUnit A).app (op ⦋0⦌) a =
      (coherentNerveVertexEquiv (realizationSingularCategory A)).symm x := by
  let a : A _⦋0⦌ := (coherentRealizationObjectsIso.app A).hom.hom x
  refine ⟨a, ?_⟩
  apply (coherentNerveVertexEquiv (realizationSingularCategory A)).injective
  rw [Equiv.apply_symm_apply]
  have hu := printedYonedaObject_unit a
  change coherentNerveVertexEquiv (realizationSingularCategory A)
    ((topUnit A).app (op ⦋0⦌) a) = printedYonedaObject a at hu
  rw [hu]
  change (coherentRealizationObjectsIso.app A).inv.hom
    ((coherentRealizationObjectsIso.app A).hom.hom x) = x
  exact ConcreteCategory.congr_hom (coherentRealizationObjectsIso.app A).hom_inv_id x

private theorem sharedRightMappingSpaceMap_congr {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : f = g) (a b : X _⦋0⦌) :
    LeanFormalizations.Quasicategories.rightMappingSpaceMap f a b =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap g a b ≫
        eqToHom (by rw [h]) := by
  subst h
  simp

set_option backward.isDefEq.respectTransparency false in
/-- If `f : A ⟶ B` is a fully faithful functor between quasicategories, then
`realizationSingularMap f` induces geometric weak equivalences on all Hom Kan complexes. -/
theorem geometric_realizationSingularMap_of_isFullyFaithful {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SimplicialMap.IsFullyFaithful f)
    (x y : realizationSingularCategory A) :
    simplicialGeometricWeakEquivalences ((realizationSingularMap f).map x y) := by
  let CA := realizationSingularCategory A
  let CB := realizationSingularCategory B
  let : (simplicialNerveFunctor.obj CA).Quasicategory := nerve_quasicategory_of_locallyKan CA (rsKan A)
  let : (simplicialNerveFunctor.obj CB).Quasicategory := nerve_quasicategory_of_locallyKan CB (rsKan B)
  have hA : categoricalEquivalences (topUnit A) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
  have hB : categoricalEquivalences (topUnit B) :=
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence B).categoricalEquivalences
  obtain ⟨a, ha⟩ := topUnit_surjective_vertices A x
  obtain ⟨b, hb⟩ := topUnit_surjective_vertices A y
  rw [geometric_enrichedMap_iff_rightMappingSpaceMap (rsKan A) (rsKan B),
    geometric_bookRightMappingSpaceMap_iff_shared, ← ha, ← hb]
  have : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have hMapA : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit A) a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hA).2 a b)
  have hMapf : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap f a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hf a b)
  have hMapB : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit B)
        (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b)) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (((categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse _).1 hB).2 _ _)
  have hComp : LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit A) a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (simplicialNerveFunctor.map (realizationSingularMap f))
        ((topUnit A).app (op ⦋0⦌) a) ((topUnit A).app (op ⦋0⦌) b) =
      LeanFormalizations.Quasicategories.rightMappingSpaceMap f a b ≫
      LeanFormalizations.Quasicategories.rightMappingSpaceMap (topUnit B)
        (f.app (op ⦋0⦌) a) (f.app (op ⦋0⦌) b) ≫
      eqToHom (congrArg₂ LeanFormalizations.Quasicategories.rightMappingSpace
        (ConcreteCategory.congr_hom (NatTrans.congr_app (topUnit_naturality f) (op ⦋0⦌)) a)
        (ConcreteCategory.congr_hom (NatTrans.congr_app (topUnit_naturality f) (op ⦋0⦌)) b)) := by
    rw [← Category.assoc, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
      ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact sharedRightMappingSpaceMap_congr (topUnit_naturality f).symm a b
  rw [← MorphismProperty.precomp_iff simplicialGeometricWeakEquivalences _ _ hMapA, hComp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ hMapf
    (simplicialGeometricWeakEquivalences.comp_mem _ _ hMapB
      (simplicialGeometricWeakEquivalences.of_isIso _))

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `printedYonedaEmbedding` for a fully faithful functor between
quasicategories is a homotopy equivalence. -/
theorem areHomotopic_printedYonedaEmbedding_of_isFullyFaithful {A B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SimplicialMap.IsFullyFaithful f) :
    AreHomotopic (printedYonedaEmbedding A)
      ((SSet.uliftFunctor.{u + 1, u}).map f ≫ printedYonedaEmbedding B ≫
        (pre ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f))).app spaces.{u}) := by
  have hMap : AreHomotopic (printedYonedaMap A)
      ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f ⊗ₘ f) ≫ printedYonedaMap B) := by
    have hA : printedYonedaMap A = (SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) ≫
        liftedSimplicialNerveMap (coherentTwoVariableHom (realizationSingularCategory A) (rsKan A)) :=
      printedYonedaMap_eq_twoVarBase A
    have hB : (SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map f ⊗ₘ f) ≫ printedYonedaMap B =
        (SSet.uliftFunctor.{u + 1, u}).map (twoVarBase A) ≫
        liftedSimplicialNerveMap (pulledTwoVariableHom (rsKan B) (realizationSingularMap f)) := by
      rw [printedYonedaMap_eq_twoVarBase B, ← Functor.map_comp_assoc, twoVarBase_naturality f,
        Functor.map_comp, Category.assoc]
      rfl
    rw [hA, hB]
    exact (areHomotopic_twoVariableHom (rsKan A) (rsKan B) (realizationSingularMap f)
      (geometric_realizationSingularMap_of_isFullyFaithful hf)).comp_left _
  let : coherentIso.{u + 1}.KanComplex := coherentIso_kanComplex
  obtain ⟨H, h₀, h₁⟩ := (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).1 hMap
  apply (areHomotopic_iff_exists_contractibleKanCylinder_hom
    coherentIso_isWeaklyContractible coherentIso_x₀_ne_x₁ _ _).2
  refine ⟨curry ((α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
      ((SSet.uliftFunctor.{u + 1, u}).obj A) coherentIso.{u + 1}).inv ≫
    (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ coherentIso.{u + 1}) ≫ H),
    ?_, ?_⟩
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : (((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁
          endpoint ((SSet.uliftFunctor.{u + 1, u}).obj A) coherentIso.x₀) ≫
        (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
          ((SSet.uliftFunctor.{u + 1, u}).obj A) coherentIso.{u + 1}).inv) ≫
        (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ coherentIso.{u + 1}) =
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ≫
          endpoint ((SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) coherentIso.x₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₀]
    unfold printedYonedaEmbedding
    rw [uncurry_curry]
  · apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    have h : (((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁
          endpoint ((SSet.uliftFunctor.{u + 1, u}).obj A) coherentIso.x₁) ≫
        (α_ ((SSet.uliftFunctor.{u + 1, u}).obj A.op)
          ((SSet.uliftFunctor.{u + 1, u}).obj A) coherentIso.{u + 1}).inv) ≫
        (Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ▷ coherentIso.{u + 1}) =
        Functor.LaxMonoidal.μ (SSet.uliftFunctor.{u + 1, u}) A.op A ≫
          endpoint ((SSet.uliftFunctor.{u + 1, u}).obj (A.op ⊗ A)) coherentIso.x₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> rfl
    rw [← Category.assoc, ← Category.assoc, h, Category.assoc, h₁]
    unfold printedYonedaEmbedding
    rw [uncurry_natural_left, uncurry_pre_app, uncurry_curry,
      ← Category.assoc (Functor.LaxMonoidal.μ _ _ _),
      ← Category.assoc ((SSet.uliftFunctor.{u + 1, u}).obj A.op ◁ _),
      ← MonoidalCategory.tensorHom_def', ← Category.assoc]
    congr 1
    exact (Functor.LaxMonoidal.μ_natural (SSet.uliftFunctor.{u + 1, u}) (opFunctor.map f) f).symm

end

end HigherToposTheory
