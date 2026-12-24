module

public import HigherToposTheory.Chapter2.OrdinaryCoherentBase
public import HigherToposTheory.Chapter5.ProductPreservingDiagramSimplicial
public import HigherToposTheory.Chapter1.SimplicialCategoryProducts
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence

/-!
# Evaluation of strict simplicial diagrams of Kan complexes

Let `C` be a small ordinary category. Functors `C ⥤ SSet` with Kan values form a simplicial
category `KanDiagram C`, with the end of the pointwise mapping spaces as hom objects. A pair of a
chain in `C` and a coherent simplex of diagrams has a pointwise value, a coherent simplex of Kan
complexes. This is the evaluation map `evalNerve C : N(C) ⊗ N(KanDiagram C) ⟶ spaces`, and
`evalMap C` is its adjoint, from `N(KanDiagram C)` to functors from `N(C)` to spaces.

A simplicial functor on the product of `C` with a small simplicial category `P` has slices, which
are diagrams on `C` depending functorially on the object of `P` (`sliceFunctor`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open Enriched.FunctorCategory

universe v u

namespace HigherToposTheory.StrictDiagram

noncomputable section

/-- The simplicial category of Kan complexes used in the definition of spaces. -/
@[reducible] def kanEnrichment : EnrichedOrdinaryCategory SSet.{u} KanCat.{u} := inferInstance

/-- The enriched category underlying `kanEnrichment`. -/
@[reducible] def kanEnriched : EnrichedCategory SSet.{u} KanCat.{u} :=
  kanEnrichment.toEnrichedCategory

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) selfEnrichment : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) selfEnriched : EnrichedCategory SSet.{u} SSet.{u} :=
  selfEnrichment.toEnrichedCategory

local instance diagramEnrichment (J : Type u) [SmallCategory J] :
    EnrichedOrdinaryCategory SSet.{u} (J ⥤ SSet.{u}) :=
  Enriched.FunctorCategory.enrichedOrdinaryCategory SSet.{u} SSet.{u} J

variable (C : Type u) [SmallCategory C]

/-- The strict diagrams with values in Kan complexes. -/
abbrev KanDiagram : Type (u + 1) :=
  ObjectProperty.FullSubcategory fun F : C ⥤ SSet.{u} ↦ ∀ a, (F.obj a).KanComplex

variable {C}

section Composition

variable {D : Type v} [EnrichedCategory SSet.{u} D]

/-- Composition of simplices of the hom objects. -/
def smul {x y z : D} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d)
    (g : (y ⟶[SSet.{u}] z).obj d) : (x ⟶[SSet.{u}] z).obj d :=
  (eComp SSet.{u} x y z).app d (f, g)

theorem smul_assoc {w x y z : D} {d : SimplexCategoryᵒᵖ} (f : (w ⟶[SSet.{u}] x).obj d)
    (g : (x ⟶[SSet.{u}] y).obj d) (h : (y ⟶[SSet.{u}] z).obj d) :
    smul (smul f g) h = smul f (smul g h) :=
  congr($(e_assoc SSet.{u} w x y z).app d (f, g, h))

/-- The identity simplex in each degree. -/
def one (x : D) (d : SimplexCategoryᵒᵖ) : (x ⟶[SSet.{u}] x).obj d :=
  (eId SSet.{u} x).app d PUnit.unit

theorem one_smul {x y : D} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d) :
    smul (one x d) f = f :=
  congr($(e_id_comp SSet.{u} x y).app d f)

theorem smul_one {x y : D} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d) :
    smul f (one y d) = f :=
  congr($(e_comp_id SSet.{u} x y).app d f)

theorem smul_interchange {v w x x' y z : D} {d : SimplexCategoryᵒᵖ}
    (a : (v ⟶[SSet.{u}] w).obj d) (b : (w ⟶[SSet.{u}] x).obj d) (c : (x ⟶[SSet.{u}] y).obj d)
    (e : (y ⟶[SSet.{u}] z).obj d) (c' : (w ⟶[SSet.{u}] x').obj d)
    (b' : (x' ⟶[SSet.{u}] y).obj d) (h : smul c' b' = smul b c) :
    smul (smul a b) (smul c e) = smul (smul a c') (smul b' e) := by
  rw [smul_assoc, smul_assoc, ← smul_assoc b, ← smul_assoc c', h]

theorem map_smul {E : Type*} [EnrichedCategory SSet.{u} E] (F : EnrichedFunctor SSet.{u} D E)
    {x y z : D} {d : SimplexCategoryᵒᵖ} (f : (x ⟶[SSet.{u}] y).obj d)
    (g : (y ⟶[SSet.{u}] z).obj d) :
    (F.map x z).app d (smul f g) = smul ((F.map x y).app d f) ((F.map y z).app d g) :=
  congr($(F.map_comp x y z).app d (f, g))

theorem map_one {E : Type*} [EnrichedCategory SSet.{u} E] (F : EnrichedFunctor SSet.{u} D E)
    (x : D) (d : SimplexCategoryᵒᵖ) :
    (F.map x x).app d (one x d) = one (F.obj x) d :=
  congr($(F.map_id x).app d PUnit.unit)

end Composition

/-- The action of an ordinary diagram on the constant hom simplicial sets of its index. -/
abbrev act (F : C ⥤ SSet.{u}) :
    EnrichedFunctor SSet.{u} (discreteSimplicialCategory (Cat.of C)) SSet.{u} :=
  ordinaryFunctorEnriched F

/-- The component at an index of a simplex of the mapping space of two diagrams. -/
def comp {F G : C ⥤ SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (h : (F ⟶[SSet.{u}] G).obj d) (c : C) :
    (EnrichedCategory.Hom (V := SSet.{u}) (F.obj c) (G.obj c)).obj d :=
  (enrichedHomπ SSet.{u} F G c).app d h

theorem comp_smul {F G H : C ⥤ SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (h : (F ⟶[SSet.{u}] G).obj d) (k : (G ⟶[SSet.{u}] H).obj d) (c : C) :
    comp (smul h k) c = smul (comp h c) (comp k c) :=
  congr($(enrichedComp_π SSet.{u} F G H c).app d (h, k))

theorem comp_one (F : C ⥤ SSet.{u}) (d : SimplexCategoryᵒᵖ) (c : C) :
    comp (one F d) c = one (F.obj c) d :=
  congr($(enrichedId_π SSet.{u} F c).app d PUnit.unit)

/-- Simplices of the mapping space commute with the actions of the two diagrams. -/
theorem comp_naturality {F G : C ⥤ SSet.{u}} {d : SimplexCategoryᵒᵖ}
    (h : (F ⟶[SSet.{u}] G).obj d) {a b : C} (f : a ⟶ b) :
    smul (comp h a) (((act G).map a b).app d f) =
      smul (((act F).map a b).app d f) (comp h b) :=
  congr($(enrichedHom_condition' SSet.{u} F G f).app d h)

/-- Evaluation, from an arrow of the index and a simplex of a mapping space. -/
def evalHom (F G : C ⥤ SSet.{u}) (a b : C) :
    (((show discreteSimplicialCategory (Cat.of C) from a) ⟶[SSet.{u}]
      (show discreteSimplicialCategory (Cat.of C) from b)) ⊗ (F ⟶[SSet.{u}] G)) ⟶
      EnrichedCategory.Hom (F.obj a) (G.obj b) :=
  ((act F).map a b ⊗ₘ enrichedHomπ SSet.{u} F G b) ≫
    eComp SSet.{u} (F.obj a) (F.obj b) (G.obj b)

variable {A : Type v} [EnrichedCategory SSet.{u} A]

/-- Composition in the simplicial category of Kan complexes is that of simplicial sets. -/
theorem kan_eComp (X Y Z : KanCat.{u}) :
    eComp SSet.{u} X Y Z = eComp SSet.{u} X.obj Y.obj Z.obj := by
  with_unfolding_all rfl

/-- Identities in the simplicial category of Kan complexes are those of simplicial sets. -/
theorem kan_eId (X : KanCat.{u}) : eId SSet.{u} X = eId SSet.{u} X.obj := by
  with_unfolding_all rfl

/-- Pair a functor to the index with a functor to strict diagrams. -/
def pairing (φ : EnrichedFunctor SSet.{u} A (discreteSimplicialCategory (Cat.of C)))
    (G : EnrichedFunctor SSet.{u} A (KanDiagram C)) :
    EnrichedFunctor SSet.{u} A KanCat.{u} where
  obj x := ⟨(G.obj x).obj.obj (φ.obj x), (G.obj x).property _⟩
  map x y := lift (φ.map x y) (G.map x y) ≫ evalHom (G.obj x).obj (G.obj y).obj (φ.obj x) (φ.obj y)
  map_id x := by
    rw [kan_eId]
    ext d : 2
    ext ⟨⟩
    change smul (((act (G.obj x).obj).map _ _).app d ((φ.map x x).app d (one x d)))
      (comp ((G.map x x).app d (one x d)) (φ.obj x)) = one _ d
    rw [map_one, map_one, map_one]
    exact (one_smul _).trans (comp_one _ _ _)
  map_comp x y z := by
    rw [kan_eComp]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    change smul (((act (G.obj x).obj).map _ _).app d ((φ.map x z).app d (smul f g)))
        (comp ((G.map x z).app d (smul f g)) (φ.obj z)) =
      smul (smul (((act (G.obj x).obj).map _ _).app d ((φ.map x y).app d f))
          (comp ((G.map x y).app d f) (φ.obj y)))
        (smul (((act (G.obj y).obj).map _ _).app d ((φ.map y z).app d g))
          (comp ((G.map y z).app d g) (φ.obj z)))
    rw [map_smul, map_smul, map_smul]
    refine (congrArg _ (comp_smul (F := (G.obj x).obj) (G := (G.obj y).obj) (H := (G.obj z).obj)
      _ _ _)).trans ?_
    exact smul_interchange _ _ _ _ _ _ (comp_naturality _ _)

theorem pairing_precomp {B : Type*} [EnrichedCategory SSet.{u} B]
    (θ : EnrichedFunctor SSet.{u} B A)
    (φ : EnrichedFunctor SSet.{u} A (discreteSimplicialCategory (Cat.of C)))
    (G : EnrichedFunctor SSet.{u} A (KanDiagram C)) :
    θ.comp SSet.{u} (pairing φ G) = pairing (θ.comp SSet.{u} φ) (θ.comp SSet.{u} G) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  exact Category.comp_id _

private theorem discreteNerveChain_precomp {m n : ℕ} (a : SimplexCategory.mk m ⟶ .mk n)
    (c : ComposableArrows C n) :
    discreteNerveChain ((nerve C).map a.op c) =
      cosimplicialThickening.map a ≫ discreteNerveChain c :=
  congr($((nerveToDiscreteSimplicialNerve C).naturality a.op) c)

/-- The evaluation `N(C) × N(D) ⟶ N(Kan)`, where `D` is the simplicial category of strict
diagrams of Kan complexes. A pair of simplices is sent to the pointwise value of the coherent
simplex of diagrams along the chain of indices. -/
def evalNerve (C : Type u) [SmallCategory C] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⊗ SimplicialNerve (KanDiagram C) ⟶
      spaces.{u} where
  app d := ↾fun p ↦ pairing (A := cosimplicialThickening.{u}.obj d.unop)
    (discreteNerveChain p.1.down) p.2
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨c⟩, s⟩
    refine Eq.trans ?_ (pairing_precomp (cosimplicialThickening.map a.unop)
      (discreteNerveChain c) s).symm
    exact congrArg (fun k ↦ pairing k _) (discreteNerveChain_precomp a.unop c)

/-- The natural map from the coherent nerve of strict diagrams of Kan complexes to the
∞-category of functors from the ordinary nerve to spaces. It is adjoint to evaluation. -/
def evalMap (C : Type u) [SmallCategory C] :
    SimplicialNerve (KanDiagram C) ⟶
      functorSimplicialSet ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C)) spaces.{u} :=
  MonoidalClosed.curry (evalNerve C)

section Small

variable {P : SmallSimplicialCategory.{u}}

/-- The two-variable functor given by a simplicial family of strict diagrams. -/
def uncurried (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) :
    EnrichedFunctor SSet.{u}
      (SimplicialCategoryProduct.obj (discreteSimplicialCategory (Cat.of C)) P) KanCat.{u} :=
  pairing (SimplicialCategoryProduct.π₁ _ _)
    (EnrichedFunctor.comp SSet.{u} (SimplicialCategoryProduct.π₂ _ _) σ)

/-- The comparison of the lift of a product with the product of the lifts. -/
abbrev liftProduct (X Y : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj (X ⊗ Y) ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj X ⊗ (SSet.uliftFunctor.{u + 1, u}).obj Y :=
  lift ((SSet.uliftFunctor.{u + 1, u}).map (fst X Y)) ((SSet.uliftFunctor.{u + 1, u}).map (snd X Y))

instance (X Y : SSet.{u}) : IsIso (liftProduct X Y) := by
  refine ⟨{ app := fun d ↦ ↾fun p ↦ ULift.up (p.1.down, p.2.down), naturality := ?_ }, ?_, ?_⟩
  · intros; rfl
  · rfl
  · rfl

/-- The nerve of the two-variable functor is evaluation of the family. -/
theorem uncurried_nerve (σ : EnrichedFunctor SSet.{u} P (KanDiagram C)) {K : SSet.{u}}
    (k : K ⟶ simplicialNerveFunctor.obj P)
    (g : nerve C ⊗ K ⟶ simplicialNerveFunctor.obj
      (SimplicialCategoryProduct.obj (discreteSimplicialCategory (Cat.of C)) P))
    (h₁ : g ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₁ _ _) =
      fst _ _ ≫ nerveToDiscreteSimplicialNerve C)
    (h₂ : g ≫ simplicialNerveFunctor.map (SimplicialCategoryProduct.π₂ _ _) = snd _ _ ≫ k) :
    (SSet.uliftFunctor.{u + 1, u}).map g ≫ liftedSimplicialNerveMap (uncurried σ) =
      liftProduct _ _ ≫ (_ ◁ ((SSet.uliftFunctor.{u + 1, u}).map k ≫
        liftedSimplicialNerveMap σ)) ≫ evalNerve C := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨c, s⟩
  refine (pairing_precomp (g.app d (c, s)) (SimplicialCategoryProduct.π₁ _ _)
    (EnrichedFunctor.comp SSet.{u} (SimplicialCategoryProduct.π₂ _ _) σ)).trans ?_
  have e₁ : EnrichedFunctor.comp SSet.{u} (g.app d (c, s)) (SimplicialCategoryProduct.π₁ _ _) =
      discreteNerveChain c := congr(($h₁).app d (c, s))
  have e₂ : EnrichedFunctor.comp SSet.{u} (g.app d (c, s)) (SimplicialCategoryProduct.π₂ _ _) =
      k.app d s := congr(($h₂).app d (c, s))
  exact congrArg₂ pairing e₁ ((HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).symm.trans
    (congrArg (fun t ↦ EnrichedFunctor.comp SSet.{u} t σ) e₂))

end Small

section Slices

variable {P : SmallSimplicialCategory.{u}}

/-- The product of the constant enrichment of `C` with a simplicial category. -/
abbrev Prod (C : Type u) [SmallCategory C] (P : SmallSimplicialCategory.{u}) :
    SmallSimplicialCategory.{u} :=
  SimplicialCategoryProduct.obj (discreteSimplicialCategory (Cat.of C)) P

/-- An object of the product. -/
abbrev Prod.mk (c : C) (p : P) : Prod C P := (c, p)

/-- A simplex of a hom object of the product. -/
abbrev Prod.arrow {c c' : C} {p p' : P} {d : SimplexCategoryᵒᵖ} (f : c ⟶ c')
    (s : (p ⟶[SSet.{u}] p').obj d) :
    (EnrichedCategory.Hom (V := SSet.{u}) (Prod.mk c p) (Prod.mk c' p')).obj d := (f, s)

theorem Prod.arrow_smul {a b c : C} {p q r : P} {d : SimplexCategoryᵒᵖ} (f : a ⟶ b) (g : b ⟶ c)
    (s : (p ⟶[SSet.{u}] q).obj d) (t : (q ⟶[SSet.{u}] r).obj d) :
    smul (Prod.arrow f s) (Prod.arrow g t) = Prod.arrow (f ≫ g) (smul s t) := rfl

theorem Prod.one_eq (c : C) (p : P) (d : SimplexCategoryᵒᵖ) :
    one (Prod.mk c p) d = Prod.arrow (𝟙 c) (one p d) := rfl

variable (X : EnrichedFunctor SSet.{u} (Prod C P) SSet.{u})

/-- An arrow of the index, as a point of a hom object of the product. -/
def constArrow (P : SmallSimplicialCategory.{u}) {c c' : C} (f : c ⟶ c') (p : P) :
    𝟙_ SSet.{u} ⟶ EnrichedCategory.Hom (Prod.mk c p) (Prod.mk c' p) where
  app d := ↾fun _ ↦ Prod.arrow f (one p d)
  naturality d e a := by
    apply ConcreteCategory.hom_ext
    intro t
    refine Prod.ext ?_ ?_
    · exact (discreteSimplicialHom_restrict (C := Cat.of C) (x := c) (y := c') a f).symm
    · exact congr($((eId SSet.{u} p).naturality a) t)

/-- Fix the second variable of a simplicial functor. -/
def slice (p : P) : C ⥤ SSet.{u} where
  obj c := X.obj (Prod.mk c p)
  map f := (eHomEquiv SSet.{u}).symm (constArrow P f p ≫ X.map _ _)
  map_id c := by
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_id]
    exact X.map_id (Prod.mk c p)
  map_comp {a b c} f g := by
    apply (eHomEquiv SSet.{u}).injective
    rw [Equiv.apply_symm_apply, eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    change (X.map _ _).app d (Prod.arrow (f ≫ g) (one p d)) =
      smul ((X.map _ _).app d (Prod.arrow f (one p d)))
        ((X.map _ _).app d (Prod.arrow g (one p d)))
    rw [← map_smul, Prod.arrow_smul, one_smul]

theorem slice_act (p : P) {c c' : C} (f : c ⟶ c') (d : SimplexCategoryᵒᵖ) :
    ((act (slice X p)).map c c').app d f = (X.map _ _).app d (Prod.arrow f (one p d)) := by
  change (eHomEquiv SSet.{u} ((slice X p).map f)).app d PUnit.unit = _
  exact congr($((eHomEquiv SSet.{u}).apply_symm_apply (constArrow P f p ≫ X.map _ _)).app d
    PUnit.unit)

/-- The action of a hom object of the second variable on the slices, at one index. -/
def sliceHomAt (p q : P) (c : C) :
    (p ⟶[SSet.{u}] q) ⟶ EnrichedCategory.Hom ((slice X p).obj c) ((slice X q).obj c) :=
  lift (CartesianMonoidalCategory.toUnit _ ≫
    eId SSet.{u} (show discreteSimplicialCategory (Cat.of C) from c)) (𝟙 _) ≫
      X.map (Prod.mk c p) (Prod.mk c q)

/-- The action of a hom object of the second variable on the slices. -/
def sliceHom (p q : P) : (p ⟶[SSet.{u}] q) ⟶ (slice X p ⟶[SSet.{u}] slice X q) :=
  end_.lift (sliceHomAt X p q) (fun a b f ↦ by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro s
    change smul ((X.map (Prod.mk a p) (Prod.mk a q)).app d (Prod.arrow (𝟙 a) s))
        (((act (slice X q)).map a b).app d f) =
      smul (((act (slice X p)).map a b).app d f)
        ((X.map (Prod.mk b p) (Prod.mk b q)).app d (Prod.arrow (𝟙 b) s))
    refine (congrArg (smul _) (slice_act X q f d)).trans (Eq.trans ?_
      (congrArg (fun t ↦ smul t _) (slice_act X p f d)).symm)
    refine (map_smul X (Prod.arrow (𝟙 a) s) (Prod.arrow f (one q d))).symm.trans
      (Eq.trans ?_ (map_smul X (Prod.arrow f (one p d)) (Prod.arrow (𝟙 b) s)))
    rw [Prod.arrow_smul, Prod.arrow_smul, one_smul, smul_one, Category.id_comp, Category.comp_id])

theorem comp_sliceHom {p q : P} {d : SimplexCategoryᵒᵖ} (s : (p ⟶[SSet.{u}] q).obj d) (c : C) :
    comp ((sliceHom X p q).app d s) c = (X.map _ _).app d (Prod.arrow (𝟙 c) s) :=
  congr($(end_.lift_π (F := diagram SSet.{u} (slice X p) (slice X q))
    (sliceHomAt X p q) _ c).app d s)

/-- Simplices of the mapping space are determined by their components. -/
theorem comp_ext {F G : C ⥤ SSet.{u}} {d : SimplexCategoryᵒᵖ} {h k : (F ⟶[SSet.{u}] G).obj d}
    (e : ∀ c, comp h c = comp k c) : h = k := by
  apply (SSet.yonedaEquiv (n := d.unop)).symm.injective
  refine end_.hom_ext (F := diagram SSet.{u} F G) fun c ↦ ?_
  apply (SSet.yonedaEquiv (n := d.unop)).injective
  have hh (t : (F ⟶[SSet.{u}] G).obj d) : SSet.yonedaEquiv (n := d.unop)
      ((SSet.yonedaEquiv (n := d.unop)).symm t ≫ enrichedHomπ SSet.{u} F G c) = comp t c := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rfl
  exact (hh h).trans ((e c).trans (hh k).symm)

/-- The simplicial family of strict diagrams given by a functor of two variables. -/
def sliceFunctor (hX : ∀ x, (X.obj x).KanComplex) : EnrichedFunctor SSet.{u} P (KanDiagram C) where
  obj p := ⟨slice X p, fun _ ↦ hX _⟩
  map p q := sliceHom X p q
  map_id p := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    refine comp_ext (F := slice X p) (G := slice X p) fun c ↦ ?_
    exact (comp_sliceHom X (one p d) c).trans ((map_one X (Prod.mk c p) d).trans
      (comp_one (slice X p) d c).symm)
  map_comp p q r := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨s, t⟩
    refine comp_ext (F := slice X p) (G := slice X r) fun c ↦ ?_
    refine (comp_sliceHom X (smul s t) c).trans (Eq.trans ?_
      (comp_smul ((sliceHom X p q).app d s) ((sliceHom X q r).app d t) c).symm)
    refine Eq.trans ?_ (congrArg₂ smul (comp_sliceHom X s c) (comp_sliceHom X t c)).symm
    refine Eq.trans ?_ (map_smul X (Prod.arrow (𝟙 c) s) (Prod.arrow (𝟙 c) t))
    rw [Prod.arrow_smul, Category.id_comp]

/-- Regard a simplicial functor with Kan values as a functor to Kan complexes. -/
def kanValued {B : Type v} [EnrichedCategory SSet.{u} B] (X : EnrichedFunctor SSet.{u} B SSet.{u})
    (hX : ∀ x, (X.obj x).KanComplex) : EnrichedFunctor SSet.{u} B KanCat.{u} where
  obj x := ⟨X.obj x, hX x⟩
  map x y := X.map x y
  map_id x := (X.map_id x).trans (kan_eId ⟨X.obj x, hX x⟩).symm
  map_comp x y z := by
    rw [kan_eComp]
    exact X.map_comp x y z

/-- Forget that the values of a functor are Kan complexes. -/
def forgetKan {B : Type v} [EnrichedCategory SSet.{u} B]
    (G : EnrichedFunctor SSet.{u} B KanCat.{u}) :
    EnrichedFunctor SSet.{u} B SSet.{u} where
  obj x := (G.obj x).obj
  map x y := G.map x y
  map_id x := (G.map_id x).trans (kan_eId (G.obj x))
  map_comp x y z := by
    rw [← kan_eComp]
    exact G.map_comp x y z

private theorem slice_factor {c c' : C} {p q : P} {d : SimplexCategoryᵒᵖ} (f : c ⟶ c')
    (s : (p ⟶[SSet.{u}] q).obj d) :
    smul (((act (slice X p)).map c c').app d f) (comp ((sliceHom X p q).app d s) c') =
      (X.map _ _).app d (Prod.arrow f s) := by
  refine (congrArg₂ smul (slice_act X p f d) (comp_sliceHom X s c')).trans
    ((map_smul X (Prod.arrow f (one p d)) (Prod.arrow (𝟙 c') s)).symm.trans ?_)
  rw [Prod.arrow_smul, Category.comp_id, one_smul]

/-- A functor of two variables is recovered from its family of slices. -/
theorem uncurried_sliceFunctor (hX : ∀ x, (X.obj x).KanComplex) :
    uncurried (sliceFunctor X hX) = kanValued X hX := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  refine (Category.comp_id _).trans ?_
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, s⟩
  exact slice_factor X (c := x.1) (c' := y.1) f s

end Slices

end

end HigherToposTheory.StrictDiagram
