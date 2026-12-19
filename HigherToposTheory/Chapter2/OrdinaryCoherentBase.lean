module

public import HigherToposTheory.Chapter2.OrdinalStraightening
public import HigherToposTheory.Chapter1.DiscreteSpaces
import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# The coherent base of an ordinary diagram

A simplicial functor from a thickened ordinal into an ordinary category with
constant simplicial homs sends all paths with the same endpoints to one
arrow. Its values thus form an ordinary composable chain. This identifies
the coherent nerve of the discrete enrichment with the ordinary nerve.
Its adjoint gives the actual realization augmentation. For a strict
Kan-valued diagram, applying this comparison and then taking the nerve of
its enriched functor gives the map into the Book's spaces. This supplies the
indexing comparison in [HTT Remark 3.2.5.10](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=215)
for the unstraightening of strict diagrams.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev ThickPoint (n : ℕ) := SimplicialThickening (ULift.{u} (Fin (n + 1)))

private abbrev ThickOrdinal (n : ℕ) := EnrichedCat.of SSet.{u} (ThickPoint.{u} n)

private abbrev thickObj {n : ℕ} (i : Fin (n + 1)) : ThickPoint.{u} n := ⟨⟨i⟩⟩

private abbrev degZero := op ⦋0⦌

private abbrev fullPath {n : ℕ} {i j : Fin (n + 1)} (h : i ≤ j) :
    SimplicialThickening.Path (ULift.up i : ULift.{u} (Fin (n + 1))) (ULift.up j) :=
  SimplicialThickening.Path.Icc h

private def ordinalDegreeChain (n : ℕ) :
    Fin (n + 1) ⥤ degreeCat (ThickOrdinal.{u} n) degZero where
  obj := thickObj
  map {i j} h := ComposableArrows.mk₀ (fullPath (leOfHom h))
  map_id i := by
    apply ComposableArrows.ext₀
    change fullPath (le_refl i) =
      (𝟙 (thickObj.{u} i) : (thickObj i : ThickPoint.{u} n) ⟶ thickObj i)
    apply SimplicialThickening.Path.ext
    rw [fullPath, SimplicialThickening.Path.Icc_I, SimplicialThickening.id_I]
    exact Set.Icc_self (ULift.up i : ULift.{u} (Fin (n + 1)))
  map_comp {i j k} f g := by
    apply ComposableArrows.ext₀
    change fullPath (leOfHom (f ≫ g)) =
      @CategoryStruct.comp (ThickPoint.{u} n) _ (thickObj i) (thickObj j) (thickObj k)
        (fullPath (leOfHom f)) (fullPath (leOfHom g))
    apply SimplicialThickening.Path.ext
    apply Eq.symm
    simp only [SimplicialThickening.comp_I, fullPath, SimplicialThickening.Path.Icc_I]
    exact Set.Icc_union_Icc_eq_Icc
      (show (ULift.up i : ULift.{u} (Fin (n + 1))) ≤ ULift.up j from (show i ≤ j from leOfHom f))
      (show (ULift.up j : ULift.{u} (Fin (n + 1))) ≤ ULift.up k from (show j ≤ k from leOfHom g))

variable {C : Type u} [SmallCategory C]

private abbrev DiscreteCat (C : Type u) [SmallCategory C] :=
  discreteSimplicialCategory (Cat.of C)

private abbrev readDegree (C : Type u) [SmallCategory C] (d : SimplexCategoryᵒᵖ) :
    degreeCat (DiscreteCat C) d ⥤ C :=
  𝟭 C

private abbrev readOrdinaryChain {n : ℕ} (F : ThickOrdinal.{u} n ⟶ DiscreteCat C) :
    ComposableArrows C n :=
  ordinalDegreeChain n ⋙ degreeFunctor F degZero ⋙ readDegree C degZero

/-- A path in the lifted ordinal orders its underlying vertices. -/
theorem pathDownLE {n : ℕ}
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))}
    (p : SimplicialThickening.Path i.as j.as) : i.as.down ≤ j.as.down := by
  change i.as ≤ j.as
  exact SimplicialThickening.Path.le p

/-- A composable chain gives an enriched simplex in the discrete enrichment. -/
@[expose]
def discreteNerveChain {n : ℕ} (c : ComposableArrows C n) :
    cosimplicialThickening.{u}.obj ⦋n⦌ ⟶ discreteSimplicialCategory (Cat.of C) where
  obj i := c.obj i.as.down
  map i j :=
    { app := fun d ↦ ↾fun (p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len) ↦
        c.map (homOfLE (pathDownLE (i := i) (j := j) (p.obj 0)))
      naturality := fun _ _ a ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        exact (congrArg c.map (Subsingleton.elim _ _)).trans
          (discreteSimplicialHom_restrict (C := Cat.of C) (x := c.obj i.as.down) (y := c.obj j.as.down)
            a _).symm }
  map_id i := by
    ext d : 2
    ext p
    exact (congrArg c.map (Subsingleton.elim _ (𝟙 i.as.down))).trans (c.map_id _)
  map_comp i j k := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨p, q⟩
    let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
    let q : ComposableArrows (SimplicialThickening.Path j.as k.as) d.unop.len := q
    let f := homOfLE (pathDownLE (i := i) (j := j) (p.obj 0))
    let g := homOfLE (pathDownLE (i := j) (j := k) (q.obj 0))
    exact (congrArg c.map (Subsingleton.elim _ (f ≫ g))).trans (c.map_comp f g)

/-- The chain maps a path simplex to its underlying interval arrow. -/
theorem discreteNerveChain_map {n : ℕ} (c : ComposableArrows C n)
    (i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))) (d : SimplexCategoryᵒᵖ)
    (p : (i ⟶[SSet.{u}] j).obj d) :
    ((discreteNerveChain c).map i j).app d p =
      c.map (homOfLE (pathDownLE (i := i) (j := j) (p.obj 0))) := rfl

private theorem readOrdinaryChain_enrich {n : ℕ} (c : ComposableArrows C n) :
    readOrdinaryChain (discreteNerveChain c) = c := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun i j h ↦ ?_)
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact congrArg c.map (Subsingleton.elim _ _)

private theorem constantHom_readVertex {n : ℕ} (F : ThickOrdinal.{u} n ⟶ DiscreteCat C)
    {i j : ThickPoint.{u} n} (d : SimplexCategoryᵒᵖ)
    (x : (i ⟶[SSet.{u}] j).obj d) (r : Fin (d.unop.len + 1)) :
    (F.map i j).app d x = (F.map i j).app degZero (nerveEquiv.symm (x.obj r)) := by
  let a := SimplexCategory.const ⦋0⦌ d.unop r
  have ha : (i ⟶[SSet.{u}] j).map a.op x = nerveEquiv.symm (x.obj r) := by
    apply ComposableArrows.ext₀
    rfl
  have hr := discreteSimplicialHom_restrict (C := Cat.of C) (x := F.obj i) (y := F.obj j)
    a.op ((F.map i j).app d x)
  exact hr.symm.trans (((F.map i j).naturality_apply a.op x).symm.trans
    (congrArg ((F.map i j).app degZero) ha))

private theorem constantHom_readComparablePaths {n : ℕ} (F : ThickOrdinal.{u} n ⟶ DiscreteCat C)
    {i j : ThickPoint.{u} n} (p q : SimplicialThickening.Path i.as j.as) (h : p.I ⊆ q.I) :
    (F.map i j).app degZero (nerveEquiv.symm p) = (F.map i j).app degZero (nerveEquiv.symm q) := by
  let c := ComposableArrows.mk₁ (InducedCategory.homMk (homOfLE (X := Set _) h) : p ⟶ q)
  exact (constantHom_readVertex F (op ⦋1⦌) c 0).symm.trans
    (constantHom_readVertex F (op ⦋1⦌) c 1)

private theorem constantHom_readPaths {n : ℕ} (F : ThickOrdinal.{u} n ⟶ DiscreteCat C)
    {i j : ThickPoint.{u} n} (p q : SimplicialThickening.Path i.as j.as) :
    (F.map i j).app degZero (nerveEquiv.symm p) = (F.map i j).app degZero (nerveEquiv.symm q) := by
  let r : SimplicialThickening.Path i.as j.as :=
    { I := p.I ∪ q.I
      left := Or.inl p.left
      right := Or.inl p.right
      left_le k hk := hk.elim (p.left_le k) (q.left_le k)
      le_right k hk := hk.elim (p.le_right k) (q.le_right k) }
  exact (constantHom_readComparablePaths F p r Set.subset_union_left).trans
    (constantHom_readComparablePaths F q r Set.subset_union_right).symm

private theorem discreteNerveChain_read {n : ℕ} (F : ThickOrdinal.{u} n ⟶ DiscreteCat C) :
    discreteNerveChain (readOrdinaryChain F) = F := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  ext d : 2
  ext p
  change ((discreteNerveChain (readOrdinaryChain F)).map i j).app d p = (F.map i j).app d p
  have h := discreteNerveChain_map (readOrdinaryChain F) i j d p
  let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
  exact h.trans ((constantHom_readPaths F
    (SimplicialThickening.Path.Icc (show i.as ≤ j.as from pathDownLE (i := i) (j := j) (p.obj 0)))
      (p.obj 0)).trans
      (constantHom_readVertex F d p 0).symm)

private theorem discreteNerveChain_restrict {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ComposableArrows C n) :
    discreteNerveChain ((nerve C).map a.op c) =
      cosimplicialThickening.map a ≫ discreteNerveChain c := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  change (discreteNerveChain ((nerve C).map a.op c)).map i j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  ext d : 2
  ext p
  exact congrArg c.map (Subsingleton.elim _ _)

private theorem discreteNerveChain_comp {D : Type u} [SmallCategory D] (G : C ⥤ D) {n : ℕ}
    (c : ComposableArrows C n) :
    discreteNerveChain (c ⋙ G) = discreteNerveChain c ≫ discreteSimplicialMap G.toCatHom := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  change (discreteNerveChain (c ⋙ G)).map i j ≫ 𝟙 _ = _
  rw [Category.comp_id]
  ext d : 2
  ext p
  exact (discreteSimplicialMap_app G.toCatHom d _).symm

/-- The map from the ordinary nerve to the coherent nerve of the discrete
enrichment, given by the original composable chain. -/
@[expose]
def nerveToDiscreteSimplicialNerve (C : Type u) [SmallCategory C] :
    nerve C ⟶ simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C)) where
  app _ := ↾discreteNerveChain
  naturality _ _ f := by
    ext c
    exact discreteNerveChain_restrict f.unop c

/-- The coherent nerve of the discrete enrichment is the ordinary nerve. -/
def discreteSimplicialNerveIso (C : Type u) [SmallCategory C] :
    nerve C ≅ simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C)) := by
  have : IsIso (nerveToDiscreteSimplicialNerve C) := by
    apply (NatTrans.isIso_iff_isIso_app (nerveToDiscreteSimplicialNerve C)).2
    intro d
    rw [isIso_iff_bijective]
    exact (Equiv.mk discreteNerveChain readOrdinaryChain
      readOrdinaryChain_enrich discreteNerveChain_read).bijective
  exact asIso (nerveToDiscreteSimplicialNerve C)

@[simp]
theorem discreteSimplicialNerveIso_hom (C : Type u) [SmallCategory C] :
    (discreteSimplicialNerveIso C).hom = nerveToDiscreteSimplicialNerve C := by
  rfl

/-- The comparison of nerves is natural for arbitrary ordinary functors. -/
@[reassoc]
theorem nerveToDiscreteSimplicialNerve_naturality {D : Type u} [SmallCategory D] (G : C ⥤ D) :
    nerveMap G ≫ nerveToDiscreteSimplicialNerve D =
      nerveToDiscreteSimplicialNerve C ≫ simplicialNerveFunctor.map (discreteSimplicialMap G.toCatHom) := by
  ext d c
  exact discreteNerveChain_comp G c

/-- The actual augmentation of the coherent realization of an ordinary
nerve to the discrete enrichment, given by the nerve comparison's mate. -/
@[expose]
def coherentRealizationOrdinaryAugmentation (C : Type u) [SmallCategory C] :
    coherentRealization.obj (nerve C) ⟶ discreteSimplicialCategory (Cat.of C) :=
  (coherentRealizationAdjunction.homEquiv _ _).symm (nerveToDiscreteSimplicialNerve C)

/-- The augmentation commutes with ordinary reindexing, including
restriction to an indexing subcategory or an apex. -/
@[reassoc]
theorem coherentRealizationOrdinaryAugmentation_naturality {D : Type u} [SmallCategory D] (G : C ⥤ D) :
    coherentRealization.map (nerveMap G) ≫ coherentRealizationOrdinaryAugmentation D =
      coherentRealizationOrdinaryAugmentation C ≫ discreteSimplicialMap G.toCatHom := by
  apply (coherentRealizationAdjunction.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
  simpa only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply] using
    nerveToDiscreteSimplicialNerve_naturality G

/-- On an actual standard simplex of the indexing nerve, coherent
realization followed by the augmentation gives its enriched chain. -/
theorem coherentRealizationOrdinaryAugmentation_onSimplex {n : ℕ} (c : ComposableArrows C n) :
    (coherentRealizationStdSimplexIso.app ⦋n⦌).inv ≫
      coherentRealization.map ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm c) ≫
        coherentRealizationOrdinaryAugmentation C =
          (nerveToDiscreteSimplicialNerve C).app (op ⦋n⦌) c := by
  have h := coherentRealizationAdjunction_generator (coherentRealizationOrdinaryAugmentation C)
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋n⦌)).symm c)
  simp only [coherentRealizationOrdinaryAugmentation, Equiv.apply_symm_apply] at h
  exact h.symm

/-- For an ordinal index, the general augmentation agrees with the existing
Book augmentation on the actual standard simplex. -/
theorem coherentRealizationOrdinaryAugmentation_ordinal (n : ℕ) :
    coherentRealization.map (stdSimplex.isoNerve.{u} n).hom ≫
      coherentRealizationOrdinaryAugmentation (ULift.{u} (Fin (n + 1))) =
        coherentRealizationOrdinalAugmentation n := by
  apply (cancel_epi (coherentRealizationStdSimplexIso.app ⦋n⦌).inv).1
  let c : ComposableArrows (ULift.{u} (Fin (n + 1))) n :=
    SSet.yonedaEquiv (stdSimplex.isoNerve.{u} n).hom
  have h := coherentRealizationOrdinaryAugmentation_onSimplex c
  rw [show SSet.yonedaEquiv.symm c = (stdSimplex.isoNerve.{u} n).hom from Equiv.symm_apply_apply _ _] at h
  refine h.trans (Eq.trans ?_ (coherentRealizationOrdinalAugmentation_precomp n).symm)
  change discreteNerveChain c = thickeningToOrdinal _
  refine EnrichedFunctor.ext SSet.{u} (fun i ↦ ?_) fun i j ↦ ?_
  · exact (thickeningToOrdinal_obj _ i).symm
  · ext d : 2
    ext p
    let F := thickeningToOrdinal (ULift.{u} (Fin (n + 1)))
    exact (Preorder.subsingleton_hom (α := ULift.{u} (Fin (n + 1))) (F.obj i) (F.obj j)).elim _ _

/-- The augmentation sends the realized vertex to its original indexing
object. -/
theorem coherentRealizationOrdinaryAugmentation_vertex (a : C) :
    (coherentRealizationOrdinaryAugmentation C).obj
        (LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
          coherentRealizationObjectsIso (nerveEquiv.symm a)) = a := by
  let v := LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve C)
  let g := nerveToDiscreteSimplicialNerve C
  change ((coherentRealizationAdjunction.homEquiv _ _).symm g).obj (v (nerveEquiv.symm a)) = a
  rw [Adjunction.homEquiv_counit]
  change (coherentRealizationAdjunction.counit.app (DiscreteCat C)).obj
    ((coherentRealization.map g).obj (v (nerveEquiv.symm a))) = a
  let b := g.app (op ⦋0⦌) (nerveEquiv.symm a)
  have hu := LeanFormalizations.Quasicategories.RightMappingComparison.vertex_map
    coherentRealization coherentRealizationObjectsIso g (nerveEquiv.symm a)
  exact (congrArg (coherentRealizationAdjunction.counit.app (DiscreteCat C)).obj hu).trans
    ((coherentNerveVertexEquiv_apply b).symm.trans ((coherentNerveVertexEquiv_eval b).trans rfl))

/-- An ordinary functor into a simplicial category extends over discrete
enrichment by taking every hom simplex to the constant simplex of its
image arrow. -/
@[expose]
def ordinaryFunctorEnriched {D : Type v} [Category.{u} D] [SimplicialCategory D]
    (G : C ⥤ D) : EnrichedFunctor SSet.{u} (discreteSimplicialCategory (Cat.of C)) D where
  obj x := G.obj x
  map x y :=
    { app := fun d ↦ ↾fun f ↦ (eHomEquiv SSet.{u} (G.map
        (show (show C from x) ⟶ (show C from y) from f))).app d PUnit.unit
      naturality := fun d e a ↦ by
        apply ConcreteCategory.hom_ext
        intro f
        have h := discreteSimplicialHom_restrict (C := Cat.of C) (x := x) (y := y) a f
        change (eHomEquiv SSet.{u} (G.map ((x ⟶[SSet.{u}] y).map a f))).app e PUnit.unit =
          (G.obj x ⟶[SSet.{u}] G.obj y).map a ((eHomEquiv SSet.{u} (G.map f)).app d PUnit.unit)
        exact (congrArg (fun g ↦ (eHomEquiv SSet.{u} (G.map g)).app e PUnit.unit) h).trans
          ((eHomEquiv SSet.{u} (G.map f)).naturality_apply a PUnit.unit) }
  map_id x := by
    ext d : 2
    ext t
    have h : eHomEquiv SSet.{u} (G.map (𝟙 (show C from x))) = eId SSet.{u} (G.obj x) := by
      rw [G.map_id, eHomEquiv_id]
    exact congrArg (fun k : 𝟙_ SSet.{u} ⟶ _ ↦ k.app d PUnit.unit) h
  map_comp x y z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    have h := congrArg (eHomEquiv SSet.{u}) (G.map_comp f g)
    exact congrArg (fun k : 𝟙_ SSet.{u} ⟶ _ ↦ k.app d PUnit.unit)
      (h.trans (eHomEquiv_comp _ _ _))

/-- Regard a strict diagram of Kan complexes as an ordinary diagram in the
Book's simplicial category of Kan complexes. -/
@[expose]
def strictKanDiagram (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) : C ⥤ KanCat.{u} where
  obj a := ⟨F.obj a, hF a⟩
  map f := ObjectProperty.homMk (F.map f)
  map_id a := by
    apply ObjectProperty.hom_ext
    exact F.map_id a
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact F.map_comp f g

/-- The ordinary nerve of the diagram, after lifting its universe to the
object universe of small spaces. -/
@[expose]
def strictKanDiagramOrdinaryNerve (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ nerve KanCat.{u} where
  app _ := ↾fun c ↦ c.down ⋙ strictKanDiagram F hF
  naturality _ _ _ := rfl

/-- A strict pointwise Kan diagram gives a map from its indexing nerve into
the actual Book infinity-category of spaces. -/
@[expose]
def strictKanDiagramNerve (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve C) ⟶ spaces.{u} :=
  strictKanDiagramOrdinaryNerve F hF ≫ ordinaryToSimplicialNerve KanCat.{u}

/-- The vertex of the strict diagram's nerve is its actual diagram value. -/
theorem strictKanDiagramNerve_vertex (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) (a : C) :
    (strictKanDiagramNerve F hF).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm a)) =
      spaces.ofKan ((strictKanDiagram F hF).obj a) := by
  apply spaces.vertexEquiv.injective
  change spaces.vertexEquiv (ordinaryChainSimplex (ComposableArrows.mk₀ a ⋙ strictKanDiagram F hF)) = _
  rfl

/-- On the edge of an ordinary morphism, the enriched hom map is constant
at the actual simplicial map given by the diagram. -/
theorem strictKanDiagramNerve_edge (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex)
    {a b : C} (f : a ⟶ b) :
    ((strictKanDiagramNerve F hF).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ f))).map
      (SimplicialThickening.mk (ULift.up 0)) (SimplicialThickening.mk (ULift.up 1)) =
        CartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} ((strictKanDiagram F hF).map f) := by
  change (ordinaryChainSimplex (ComposableArrows.mk₁ f ⋙ strictKanDiagram F hF)).map _ _ = _
  exact ordinaryChainSimplex_map _ _ _ (by decide)

/-- The strict diagram's nerve is compatible with reindexing. -/
@[reassoc]
theorem strictKanDiagramNerve_restrict {D : Type u} [SmallCategory D] (G : D ⥤ C)
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveMap G) ≫ strictKanDiagramNerve F hF =
      strictKanDiagramNerve (G ⋙ F) (fun a ↦ hF (G.obj a)) := by
  ext d c
  rfl

/-- The enriched functor for the strict diagram uses the very same values and
arrows as the ordinary functor into Kan complexes. -/
def strictKanDiagramEnriched (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    EnrichedFunctor SSet.{u} (discreteSimplicialCategory (Cat.of C)) KanCat.{u} :=
  ordinaryFunctorEnriched (strictKanDiagram F hF)

/-- Postcomposition in the actual simplicial nerve, where the objects of the
target simplicial category lie in the next universe. -/
@[expose]
def liftedSimplicialNerveMap {A : SmallSimplicialCategory.{u}} {D : Type (u + 1)}
    [Category.{u} D] [SimplicialCategory D] (G : EnrichedFunctor SSet.{u} A D) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.obj A) ⟶ SimplicialNerve D where
  app _ := ↾fun x ↦ x.down.comp SSet.{u} G
  naturality _ _ _ := rfl

private theorem discreteNerveChain_comp_enriched {D : Type v} [Category.{u} D] [SimplicialCategory D]
    (G : C ⥤ D) {n : ℕ} (c : ComposableArrows C n) :
    (discreteNerveChain c).comp SSet.{u} (ordinaryFunctorEnriched G) = ordinaryChainSimplex (c ⋙ G) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  change ((discreteNerveChain c).map i j ≫ (ordinaryFunctorEnriched G).map
    (c.obj i.as.down) (c.obj j.as.down)) ≫ 𝟙 _ = (ordinaryChainSimplex (c ⋙ G)).map i j
  rw [Category.comp_id]
  by_cases h : i.as.down ≤ j.as.down
  · rw [ordinaryChainSimplex_map (c ⋙ G) i j h]
    ext d : 2
    ext p
    let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
    exact congrArg (fun f ↦ (eHomEquiv SSet.{u} (G.map (c.map f))).app d PUnit.unit)
      (Subsingleton.elim (homOfLE (pathDownLE (i := i) (j := j) (p.obj 0))) (homOfLE h))
  · ext d : 2
    ext p
    let p : ComposableArrows (SimplicialThickening.Path i.as j.as) d.unop.len := p
    exact (h (pathDownLE (i := i) (j := j) (p.obj 0))).elim

/-- The nerve of the enriched strict diagram, precomposed with the comparison
of ordinary and coherent indexing nerves, is its map to the Book's spaces. -/
theorem strictKanDiagramEnriched_nerve (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) :
    SSet.uliftFunctor.{u + 1, u}.map (nerveToDiscreteSimplicialNerve C) ≫
      liftedSimplicialNerveMap (strictKanDiagramEnriched F hF) = strictKanDiagramNerve F hF := by
  ext d c
  exact discreteNerveChain_comp_enriched (strictKanDiagram F hF) c.down

end

end HigherToposTheory
