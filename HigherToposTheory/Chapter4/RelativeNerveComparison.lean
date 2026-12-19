module

public import HigherToposTheory.Chapter3.RelativeNerve
public import HigherToposTheory.Chapter4.FilteredDiagramSimplices

/-!
# Comparing the relative nerve and the category of stage simplices

A chain of simplices in the Grothendieck construction determines a simplex of the
relative nerve by transporting last vertices along each initial segment of the chain.
This comparison is over the nerve of the indexing category. Taking the top
value of a relative simplex gives a functor in the opposite direction after
passing to its category of simplices. The resulting composites agree with the
usual last-vertex maps, the second after the simplicial homotopy induced by a
natural transformation to the functor taking the last object of a chain.
Consequently the comparison is a geometric weak equivalence.

For an ordinary filtered index, the existing Grothendieck comparison then gives
a geometric weak equivalence from the relative nerve to the vertex of an actual
colimit cocone. This is a strict diagram model for the colimit calculation in
the proof of [HTT Proposition 5.3.3.3(1)](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=412).
The comparison uses arbitrary simplicial sets as diagram values.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [SmallCategory C] {F : C ⥤ SSet.{u}}

namespace RelativeNerve

private theorem relativeSimplex_ext {n : ℕ} {x y : Simplex F n}
    (h : x.base = y.base) (hv : ∀ j, HEq (x.value j) (y.value j)) : x = y := by
  cases x
  cases y
  cases h
  congr
  exact funext fun j ↦ eq_of_heq (hv j)

private abbrev stageMap {m : ℕ} (c : ComposableArrows (DiagramSimplices F) m)
    {i j : Fin (m + 1)} (h : i ≤ j) : ⦋(c.obj i).dim⦌ ⟶ ⦋(c.obj j).dim⦌ :=
  stdSimplex.fullyFaithful.preimage (DiagramSimplices.homLeft (c.map (homOfLE h)))

private theorem stageMap_comp {m : ℕ} (c : ComposableArrows (DiagramSimplices F) m)
    {i j k : Fin (m + 1)} (h : i ≤ j) (h' : j ≤ k) :
    stageMap c h ≫ stageMap c h' = stageMap c (h.trans h') := by
  rw [← Functor.FullyFaithful.preimage_comp, ← DiagramSimplices.homLeft_comp, ← Functor.map_comp]
  rfl

private abbrev prefixIndex {m : ℕ} {j : Fin (m + 1)} (i : Fin (j.val + 1)) : Fin (m + 1) :=
  i.castLE (Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt))

private theorem prefixIndex_le {m : ℕ} {j : Fin (m + 1)} (i : Fin (j.val + 1)) :
    prefixIndex i ≤ j := Nat.le_of_lt_succ i.isLt

/-- The vertices of an initial segment of a chain of stage simplices, transported
from the last vertex of each simplex to the final simplex of the segment. -/
private def stageFlag {m : ℕ} (c : ComposableArrows (DiagramSimplices F) m)
    (j : Fin (m + 1)) : ⦋j.val⦌ ⟶ ⦋(c.obj j).dim⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i ↦ (stageMap c (prefixIndex_le i)).toOrderHom (Fin.last (c.obj (prefixIndex i)).dim)
      monotone' := by
        intro i i' h
        have hi : prefixIndex (j := j) i ≤ prefixIndex i' := h
        have hh := congrArg (fun a : ⦋(c.obj (prefixIndex (j := j) i)).dim⦌ ⟶ ⦋(c.obj j).dim⦌ ↦
          a.toOrderHom (Fin.last (c.obj (prefixIndex (j := j) i)).dim)) (stageMap_comp c hi (prefixIndex_le i'))
        change (stageMap c (prefixIndex_le i)).toOrderHom
          (Fin.last (c.obj (prefixIndex (j := j) i)).dim) ≤ _
        rw [← hh]
        exact (stageMap c (prefixIndex_le i')).toOrderHom.monotone (Fin.le_last _) }

private theorem stageFlag_prefix {m : ℕ} (c : ComposableArrows (DiagramSimplices F) m)
    {i j : Fin (m + 1)} (h : i ≤ j) :
    prefixInclusion (show i.val ≤ j.val from h) ≫ stageFlag c j =
      stageFlag c i ≫ stageMap c h := by
  ext k : 3
  exact (congrArg (fun a : ⦋(c.obj (prefixIndex (j := i) k)).dim⦌ ⟶ ⦋(c.obj j).dim⦌ ↦
    a.toOrderHom (Fin.last (c.obj (prefixIndex (j := i) k)).dim))
      (stageMap_comp c (prefixIndex_le k) h)).symm

private theorem stageFlag_restrict {d e : SimplexCategory} (a : d ⟶ e)
    (c : ComposableArrows (DiagramSimplices F) e.len) (j : Fin (d.len + 1)) :
    stageFlag ((nerve (DiagramSimplices F)).map a.op c) j =
      prefixRestriction a j ≫ stageFlag c (a.toOrderHom j) := by
  ext i : 3
  rfl

/-- The relative simplex determined by a chain of stage simplices. -/
private def ofStageChain {n : ℕ} (c : ComposableArrows (DiagramSimplices F) n) : Simplex F n where
  base := c ⋙ diagramSimplicesForget F
  value j := stdSimplex.map (RelativeNerve.stageFlag c j) ≫ (c.obj j).simplex
  compatible {i j} h := by
    change stdSimplex.map (prefixInclusion _) ≫ stdSimplex.map (RelativeNerve.stageFlag c j) ≫
      (c.obj j).simplex = (stdSimplex.map (RelativeNerve.stageFlag c i) ≫ (c.obj i).simplex) ≫
        F.map (c.map (homOfLE h)).base
    rw [← Functor.map_comp_assoc, stageFlag_prefix c h, Functor.map_comp_assoc,
      stdSimplex.fullyFaithful.map_preimage, DiagramSimplices.w, Category.assoc]

end RelativeNerve

open RelativeNerve

/-- The nerve of the category of stage simplices maps to the relative nerve by
taking the last vertices in each initial segment of a chain. -/
def diagramSimplicesToRelativeNerve (F : C ⥤ SSet.{u}) :
    nerve (DiagramSimplices F) ⟶ relativeNerve F where
  app _ := ↾fun c ↦ RelativeNerve.ofStageChain c
  naturality {d e} a := by
    ext c
    refine RelativeNerve.relativeSimplex_ext rfl (fun j ↦ heq_of_eq ?_)
    change stdSimplex.map (RelativeNerve.stageFlag ((nerve (DiagramSimplices F)).map a c) j) ≫ _ =
      stdSimplex.map (prefixRestriction a.unop j) ≫ stdSimplex.map (RelativeNerve.stageFlag c _) ≫ _
    exact (congrArg (fun f ↦ stdSimplex.{u}.map f ≫ (c.obj (a.unop.toOrderHom j)).simplex)
      (RelativeNerve.stageFlag_restrict a.unop c j)).trans (Functor.map_comp_assoc _ _ _ _)

/-- The comparison of total spaces commutes with the projections to the indexing nerve. -/
@[reassoc]
theorem diagramSimplicesToRelativeNerve_projection (F : C ⥤ SSet.{u}) :
    diagramSimplicesToRelativeNerve F ≫ relativeNerveProjection F =
      nerveMap (diagramSimplicesForget F) := by
  ext d c
  rfl

namespace CategoryOfSimplices

variable {X : SSet.{u}}

private abbrev ordinalMap {x y : CategoryOfSimplices X} (g : x ⟶ y) : ⦋x.dim⦌ ⟶ ⦋y.dim⦌ :=
  stdSimplex.fullyFaithful.preimage g.hom.left

private theorem ordinalMap_id (x : CategoryOfSimplices X) : ordinalMap (𝟙 x) = 𝟙 _ := by
  simp [ordinalMap, Functor.FullyFaithful.preimage_id]

private theorem ordinalMap_comp {x y z : CategoryOfSimplices X} (g : x ⟶ y) (h : y ⟶ z) :
    ordinalMap (g ≫ h) = ordinalMap g ≫ ordinalMap h := by
  simp [ordinalMap, Functor.FullyFaithful.preimage_comp]

private theorem simplex_map_ordinalMap {x y : CategoryOfSimplices X} (g : x ⟶ y) :
    X.map (ordinalMap g).op (yonedaEquiv y.simplex) = yonedaEquiv x.simplex := by
  rw [yonedaEquiv_naturality, stdSimplex.fullyFaithful.map_preimage, w]

end CategoryOfSimplices

private def lastArrow {B : Type u} [SmallCategory B] {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    {x : ComposableArrows B m} (y : ComposableArrows B n) (h : x = (nerve B).map a.op y) :
    x.right ⟶ y.right := by
  subst x
  exact CategoryOfSimplices.toLast y (a.toOrderHom (Fin.last m))

private theorem lastArrow_id {B : Type u} [SmallCategory B] {m : ℕ} (x : ComposableArrows B m)
    (h : x = (nerve B).map (𝟙 ⦋m⦌).op x) : lastArrow (𝟙 ⦋m⦌) x h = 𝟙 _ := by
  have he : (homOfLE (Fin.le_last (Fin.last m)) : Fin.last m ⟶ Fin.last m) = 𝟙 _ :=
    Subsingleton.elim _ _
  exact (congrArg x.map he).trans (x.map_id _)

private theorem lastArrow_comp {B : Type u} [SmallCategory B] {m n k : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋k⦌)
    {x : ComposableArrows B m} {y : ComposableArrows B n} (z : ComposableArrows B k)
    (ha : x = (nerve B).map a.op y) (hb : y = (nerve B).map b.op z)
    (hab : x = (nerve B).map (a ≫ b).op z) :
    lastArrow (a ≫ b) z hab = lastArrow a y ha ≫ lastArrow b z hb := by
  subst y
  subst x
  exact (CategoryOfSimplices.map_comp_toLast z
    (homOfLE (b.toOrderHom.monotone (Fin.le_last (a.toOrderHom (Fin.last m)))))).symm

private abbrev relativeData (x : CategoryOfSimplices (relativeNerve F)) : Simplex F x.dim :=
  yonedaEquiv x.simplex

private abbrev topStage {n : ℕ} (x : Simplex F n) : DiagramSimplices F :=
  DiagramSimplices.mk x.base.right (x.value (Fin.last n))

private theorem topValue_restrict {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (x : Simplex F n) :
    stdSimplex.map a ≫ x.value (Fin.last n) =
      (x.restrict a).value (Fin.last m) ≫
        F.map (CategoryOfSimplices.toLast x.base (a.toOrderHom (Fin.last m))) := by
  change _ = (stdSimplex.map (prefixRestriction a (Fin.last m)) ≫
    x.value (a.toOrderHom (Fin.last m))) ≫ F.map (CategoryOfSimplices.toLast x.base
      (a.toOrderHom (Fin.last m)))
  rw [Category.assoc, ← x.compatible (Fin.le_last (a.toOrderHom (Fin.last m))),
    ← Functor.map_comp_assoc]
  congr 1

private def topStageMap {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) {x : Simplex F m} (y : Simplex F n)
    (h : x = y.restrict a) : topStage x ⟶ topStage y := by
  subst x
  exact DiagramSimplices.homMk
    (CategoryOfSimplices.toLast y.base (a.toOrderHom (Fin.last m))) (stdSimplex.map a)
    (topValue_restrict a y)

private theorem topStageMap_homLeft {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) {x : Simplex F m} (y : Simplex F n)
    (h : x = y.restrict a) : DiagramSimplices.homLeft (topStageMap a y h) = stdSimplex.map a := by
  subst x
  rfl

private theorem topStageMap_base {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) {x : Simplex F m} (y : Simplex F n)
    (h : x = y.restrict a) :
    (topStageMap a y h).base = lastArrow a y.base (congrArg Simplex.base h) := by
  subst x
  rfl

private theorem topStageMap_id {n : ℕ} (x : Simplex F n)
    (h : x = x.restrict (𝟙 ⦋n⦌)) : topStageMap (𝟙 ⦋n⦌) x h = 𝟙 _ := by
  apply DiagramSimplices.hom_ext
  · exact (topStageMap_base _ _ _).trans (lastArrow_id _ _)
  · exact (topStageMap_homLeft _ _ _).trans
      ((stdSimplex.{u}.map_id _).trans (DiagramSimplices.homLeft_id (topStage x)).symm)

private theorem topStageMap_comp {m n k : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋k⦌)
    {x : Simplex F m} {y : Simplex F n} (z : Simplex F k)
    (ha : x = y.restrict a) (hb : y = z.restrict b) (hab : x = z.restrict (a ≫ b)) :
    topStageMap (a ≫ b) z hab = topStageMap a y ha ≫ topStageMap b z hb := by
  apply DiagramSimplices.hom_ext
  · exact (topStageMap_base _ _ _).trans ((lastArrow_comp _ _ _ _ _ _).trans
      (congrArg₂ (· ≫ ·) (topStageMap_base _ _ _) (topStageMap_base _ _ _)).symm)
  · rw [DiagramSimplices.homLeft_comp]
    exact (topStageMap_homLeft _ _ _).trans ((stdSimplex.{u}.map_comp _ _).trans
      (congrArg₂ (· ≫ ·) (topStageMap_homLeft _ _ _) (topStageMap_homLeft _ _ _)).symm)

/-- Taking the final stage and top value defines a functor from simplices of
the relative nerve to the Grothendieck category of stage simplices. -/
def relativeNerveToDiagramSimplices (F : C ⥤ SSet.{u}) :
    CategoryOfSimplices (relativeNerve F) ⥤ DiagramSimplices F where
  obj x := topStage (relativeData x)
  map {x y} g := topStageMap (CategoryOfSimplices.ordinalMap g) (relativeData y)
    (CategoryOfSimplices.simplex_map_ordinalMap g).symm
  map_id x := by
    apply (fun a ha ↦ ?_ : ∀ (a : ⦋x.dim⦌ ⟶ ⦋x.dim⦌) (ha : relativeData x = (relativeData x).restrict a),
      a = 𝟙 _ → topStageMap a (relativeData x) ha = 𝟙 _) _ _ (CategoryOfSimplices.ordinalMap_id x)
    intro e
    subst a
    exact topStageMap_id _ _
  map_comp {x y z} g h := by
    apply (fun a ha ↦ ?_ : ∀ (a : ⦋x.dim⦌ ⟶ ⦋z.dim⦌) (ha : relativeData x = (relativeData z).restrict a),
      a = CategoryOfSimplices.ordinalMap g ≫ CategoryOfSimplices.ordinalMap h →
      topStageMap a (relativeData z) ha = _) _ _ (CategoryOfSimplices.ordinalMap_comp g h)
    intro e
    subst a
    exact topStageMap_comp _ _ _ _ _ _

private theorem terminalFlag {n : ℕ} (c : ComposableArrows (DiagramSimplices F) n) {Z : SSet.{u}}
    (ι : F ⟶ (Functor.const C).obj Z) :
    RelativeNerve.stageFlag c (Fin.last n) = SimplexCategory.mkHom
      (CategoryOfSimplices.chainLastVertices (c ⋙ diagramSimplicesComparison ι)) := by
  ext i : 3
  rfl

/-- A cocone on a simplicial-set diagram gives a map from its relative nerve to
the cocone vertex. On each simplex it uses the top value in the final stage. -/
def relativeNerveCoconeMap {Z : SSet.{u}} (ι : F ⟶ (Functor.const C).obj Z) : relativeNerve F ⟶ Z where
  app d := ↾fun x : Simplex F d.unop.len ↦ yonedaEquiv (x.value (Fin.last d.unop.len) ≫ ι.app x.base.right)
  naturality {d e} a := by
    ext x
    rcases d with ⟨⟨n⟩⟩
    rcases e with ⟨⟨m⟩⟩
    change yonedaEquiv ((x.restrict a.unop).value (Fin.last m) ≫ ι.app (x.restrict a.unop).base.right) =
      Z.map a (yonedaEquiv (x.value (Fin.last n) ≫ ι.app x.base.right))
    let y : Simplex F n := x
    refine Eq.trans ?_ (yonedaEquiv_naturality a.unop (y.value (Fin.last n) ≫ ι.app y.base.right)).symm
    refine congrArg (SSet.yonedaEquiv (X := Z) (n := ⦋m⦌)) ?_
    have w := ι.naturality (CategoryOfSimplices.toLast y.base (a.unop.toOrderHom (Fin.last m)))
    change F.map _ ≫ ι.app y.base.right = ι.app (y.base.obj _) ≫ 𝟙 Z at w
    have w' := w.trans (Category.comp_id (ι.app (y.base.obj _)))
    exact (congrArg ((y.restrict a.unop).value (Fin.last m) ≫ ·) w'.symm).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ ι.app y.base.right) (topValue_restrict a.unop y).symm).trans
          (Category.assoc _ _ _)))

/-- In each dimension the cocone map postcomposes the final value with the
leg at the last indexing vertex. -/
theorem relativeNerveCoconeMap_app {Z : SSet.{u}} (ι : F ⟶ (Functor.const C).obj Z) {n : ℕ}
    (x : RelativeNerve.Simplex F n) :
    (relativeNerveCoconeMap ι).app (op ⦋n⦌) x =
      yonedaEquiv (x.value (Fin.last n) ≫ ι.app x.base.right) := by
  rfl

/-- Restricting the cocone map to a strict fiber gives the corresponding leg. -/
@[reassoc (attr := simp)]
theorem relativeNerveFiberInclusion_coconeMap {Z : SSet.{u}}
    (ι : F ⟶ (Functor.const C).obj Z) (a : C) :
    relativeNerveFiberInclusion F a ≫ relativeNerveCoconeMap ι = ι.app a := by
  ext d v
  rcases d with ⟨⟨n⟩⟩
  let p : ⦋n⦌ ⟶ ⦋n⦌ := prefixInclusion (le_refl n)
  have h : p = 𝟙 _ := by
    ext j : 3
    rfl
  change SSet.yonedaEquiv ((stdSimplex.map p ≫ SSet.yonedaEquiv.symm v) ≫ ι.app a) =
    (ι.app a).app (op ⦋n⦌) v
  rw [h, stdSimplex.{u}.map_id, Category.id_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- The map of a cocone agrees with the existing last-vertex map on the nerve
of the category of stage simplices. -/
@[reassoc]
theorem diagramSimplicesToRelativeNerve_coconeMap {Z : SSet.{u}}
    (ι : F ⟶ (Functor.const C).obj Z) :
    diagramSimplicesToRelativeNerve F ≫ relativeNerveCoconeMap ι = diagramSimplicesLastVertex ι := by
  ext d c
  rcases d with ⟨⟨n⟩⟩
  change yonedaEquiv ((stdSimplex.map (RelativeNerve.stageFlag c (Fin.last n)) ≫ c.right.simplex) ≫
    ι.app c.right.base) = yonedaEquiv (CategoryOfSimplices.lastVertexSimplex
      (c ⋙ diagramSimplicesComparison ι))
  refine congrArg (SSet.yonedaEquiv (X := Z) (n := ⦋n⦌)) ?_
  let chain : ComposableArrows (DiagramSimplices F) n := c
  exact (congrArg (fun f ↦ (stdSimplex.{u}.map f ≫ chain.right.simplex) ≫ ι.app chain.right.base)
    (terminalFlag chain ι)).trans (Category.assoc _ _ _)

private abbrev nerveData {B : Type u} [SmallCategory B] (x : CategoryOfSimplices (nerve B)) :
    ComposableArrows B x.dim := yonedaEquiv x.simplex

private def nerveLastObject {B : Type u} [SmallCategory B] :
    CategoryOfSimplices (nerve B) ⥤ B where
  obj x := (nerveData x).right
  map {x y} g := lastArrow (CategoryOfSimplices.ordinalMap g) (nerveData y)
    (CategoryOfSimplices.simplex_map_ordinalMap g).symm
  map_id x := by
    apply (fun a ha ↦ ?_ : ∀ (a : ⦋x.dim⦌ ⟶ ⦋x.dim⦌) (ha : nerveData x = (nerve B).map a.op (nerveData x)),
      a = 𝟙 _ → lastArrow a (nerveData x) ha = 𝟙 _) _ _ (CategoryOfSimplices.ordinalMap_id x)
    intro e
    subst a
    exact lastArrow_id _ _
  map_comp {x y z} f g := by
    apply (fun a ha ↦ ?_ : ∀ (a : ⦋x.dim⦌ ⟶ ⦋z.dim⦌) (ha : nerveData x = (nerve B).map a.op (nerveData z)),
      a = CategoryOfSimplices.ordinalMap f ≫ CategoryOfSimplices.ordinalMap g →
        lastArrow a (nerveData z) ha = _) _ _ (CategoryOfSimplices.ordinalMap_comp f g)
    intro e
    subst a
    exact lastArrow_comp _ _ _ _ _ _

private theorem lastArrow_whisker {B : Type u} [SmallCategory B] {m n k : ℕ}
    (a : ⦋m⦌ ⟶ ⦋n⦌) (b : ⦋n⦌ ⟶ ⦋k⦌)
    {x : ComposableArrows B m} {y : ComposableArrows B n} (z : ComposableArrows B k)
    (ha : x = (nerve B).map a.op y) (hb : y = (nerve B).map b.op z)
    (d : ⦋m⦌ ⟶ ⦋k⦌) (e : a ≫ b = d) (hd : x = (nerve B).map d.op z) :
    lastArrow a y ha = eqToHom (congrArg ComposableArrows.right hd) ≫
      z.map (homOfLE (show d.toOrderHom (Fin.last m) ≤ b.toOrderHom (Fin.last n) by
        subst d
        exact b.toOrderHom.monotone (Fin.le_last (a.toOrderHom (Fin.last m))))) ≫
        eqToHom (congrArg ComposableArrows.right hb).symm := by
  subst d
  cases hb
  cases ha
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem nerveLastObject_eq_lastVertex (B : Type u) [SmallCategory B] :
    nerveMap (nerveLastObject (B := B)) = categoryOfSimplicesLastVertex (nerve B) := by
  ext d c
  rcases d with ⟨⟨n⟩⟩
  let c : ComposableArrows (CategoryOfSimplices (nerve B)) n := c
  let flag : ⦋n⦌ ⟶ ⦋c.right.dim⦌ := SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c)
  change c ⋙ nerveLastObject = yonedaEquiv (stdSimplex.map flag ≫ c.right.simplex)
  rw [← yonedaEquiv_naturality]
  have h i : nerveData (c.obj i) = (nerve B).map (CategoryOfSimplices.ordinalMap
      (CategoryOfSimplices.toLast c i)).op (nerveData c.right) :=
    (CategoryOfSimplices.simplex_map_ordinalMap (CategoryOfSimplices.toLast c i)).symm
  apply ComposableArrows.ext (fun i ↦ congrArg ComposableArrows.right (h i))
  intro i hi
  let j : Fin (n + 1) := ⟨i, by omega⟩
  let j' : Fin (n + 1) := ⟨i+1, by omega⟩
  let g := c.map (homOfLE (show j ≤ j' from Nat.le_succ _))
  let a := CategoryOfSimplices.ordinalMap g
  let b := CategoryOfSimplices.ordinalMap (CategoryOfSimplices.toLast c j')
  have hab : a ≫ b = CategoryOfSimplices.ordinalMap (CategoryOfSimplices.toLast c j) :=
    (CategoryOfSimplices.ordinalMap_comp _ _).symm.trans
      (congrArg CategoryOfSimplices.ordinalMap (CategoryOfSimplices.map_comp_toLast _ _))
  exact lastArrow_whisker a b (nerveData c.right)
    (CategoryOfSimplices.simplex_map_ordinalMap g).symm (h j') _ hab (h j)

private theorem lastArrow_postcomp {B D : Type u} [SmallCategory B] [SmallCategory D]
    (G : B ⥤ D) {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    {x : ComposableArrows B m} (y : ComposableArrows B n) (h : x = (nerve B).map a.op y)
    (h' : x ⋙ G = (nerve D).map a.op (y ⋙ G)) :
    lastArrow a (y ⋙ G) h' = G.map (lastArrow a y h) := by
  subst x
  rfl

private theorem stageFlag_last_natural {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (c : ComposableArrows (DiagramSimplices F) n) :
    RelativeNerve.stageFlag ((nerve (DiagramSimplices F)).map a.op c) (Fin.last m) ≫
      RelativeNerve.stageMap c (Fin.le_last (a.toOrderHom (Fin.last m))) =
    a ≫ RelativeNerve.stageFlag c (Fin.last n) := by
  ext i : 3
  exact congrArg (fun f : ⦋(c.obj (a.toOrderHom i)).dim⦌ ⟶ ⦋c.right.dim⦌ ↦
    f.toOrderHom (Fin.last (c.obj (a.toOrderHom i)).dim))
    (RelativeNerve.stageMap_comp c (a.toOrderHom.monotone (Fin.le_last i))
      (Fin.le_last (a.toOrderHom (Fin.last m))))

private def comparisonToLastObject (F : C ⥤ SSet.{u}) :
    CategoryOfSimplices.map (diagramSimplicesToRelativeNerve F) ⋙ relativeNerveToDiagramSimplices F ⟶
      nerveLastObject (B := DiagramSimplices F) where
  app x := DiagramSimplices.homMk (𝟙 (nerveData x).right.base)
    (stdSimplex.map (RelativeNerve.stageFlag (nerveData x) (Fin.last x.dim))) (by
      change _ = (stdSimplex.map (RelativeNerve.stageFlag (nerveData x) (Fin.last x.dim)) ≫
        (nerveData x).right.simplex) ≫ F.map (𝟙 (nerveData x).right.base)
      rw [F.map_id, Category.comp_id]
      rfl)
  naturality {x y} g := by
    let a := CategoryOfSimplices.ordinalMap g
    have h : nerveData x = (nerve (DiagramSimplices F)).map a.op (nerveData y) :=
      (CategoryOfSimplices.simplex_map_ordinalMap g).symm
    let ψ := diagramSimplicesToRelativeNerve F
    let g' := (CategoryOfSimplices.map ψ).map g
    have h' : RelativeNerve.ofStageChain (nerveData x) = (RelativeNerve.ofStageChain (nerveData y)).restrict a :=
      (CategoryOfSimplices.simplex_map_ordinalMap g').symm
    apply DiagramSimplices.hom_ext
    · change (topStageMap a _ h').base ≫ 𝟙 _ = 𝟙 _ ≫ (lastArrow a (nerveData y) h).base
      rw [Category.comp_id, Category.id_comp, topStageMap_base]
      exact lastArrow_postcomp (diagramSimplicesForget F) a (nerveData y) h _
    · rw [DiagramSimplices.homLeft_comp, DiagramSimplices.homLeft_comp]
      change DiagramSimplices.homLeft (topStageMap a _ h') ≫ stdSimplex.map _ =
        stdSimplex.map _ ≫ DiagramSimplices.homLeft (lastArrow a (nerveData y) h)
      rw [topStageMap_homLeft]
      have hh := stageFlag_last_natural a (nerveData y)
      revert h h'
      generalize nerveData x = cx
      intro hx
      cases hx
      intro h'
      have w : stdSimplex.map (RelativeNerve.stageMap (nerveData y)
          (Fin.le_last (a.toOrderHom (Fin.last x.dim)))) =
          DiagramSimplices.homLeft (lastArrow a (nerveData y) rfl) :=
        stdSimplex.fullyFaithful.map_preimage _
      exact ((stdSimplex.{u}.map_comp _ _).symm.trans
        (congrArg stdSimplex.{u}.map hh.symm)).trans
        ((stdSimplex.{u}.map_comp _ _).trans (congrArg (stdSimplex.map _ ≫ ·) w))

private theorem relativeNerveToDiagramSimplices_forget (F : C ⥤ SSet.{u}) :
    relativeNerveToDiagramSimplices F ⋙ diagramSimplicesForget F =
      CategoryOfSimplices.map (relativeNerveProjection F) ⋙ nerveLastObject := by
  refine CategoryTheory.Functor.ext
    (F := relativeNerveToDiagramSimplices F ⋙ diagramSimplicesForget F)
    (G := CategoryOfSimplices.map (relativeNerveProjection F) ⋙ nerveLastObject) (fun _ ↦ rfl) ?_
  intro x y g
  erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact topStageMap_base _ _ (CategoryOfSimplices.simplex_map_ordinalMap g).symm

private theorem comparison_lastVertex_projection (F : C ⥤ SSet.{u}) :
    nerveMap (relativeNerveToDiagramSimplices F) ≫ diagramSimplicesToRelativeNerve F ≫
      relativeNerveProjection F =
        categoryOfSimplicesLastVertex (relativeNerve F) ≫ relativeNerveProjection F := by
  rw [diagramSimplicesToRelativeNerve_projection]
  change nerveMap (relativeNerveToDiagramSimplices F ⋙ diagramSimplicesForget F) = _
  rw [relativeNerveToDiagramSimplices_forget]
  change nerveMap (CategoryOfSimplices.map (relativeNerveProjection F)) ≫
    nerveMap (nerveLastObject (B := C)) = _
  rw [nerveLastObject_eq_lastVertex]
  exact categoryOfSimplicesLastVertex_naturality _

private theorem comparisonFlag {n : ℕ}
    (c : ComposableArrows (CategoryOfSimplices (relativeNerve F)) n) (j : Fin (n + 1)) :
    RelativeNerve.stageFlag (c ⋙ relativeNerveToDiagramSimplices F) j ≫
      prefixRestriction (CategoryOfSimplices.ordinalMap (CategoryOfSimplices.toLast c j))
        (Fin.last (c.obj j).dim) =
    prefixRestriction (SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c)) j := by
  ext i : 3
  have hc := CategoryOfSimplices.map_comp_toLast c (homOfLE (RelativeNerve.prefixIndex_le i))
  have hg := topStageMap_homLeft _ _ (CategoryOfSimplices.simplex_map_ordinalMap
    (c.map (homOfLE (RelativeNerve.prefixIndex_le i)))).symm
  apply Fin.ext
  change ((CategoryOfSimplices.ordinalMap (CategoryOfSimplices.toLast c j)).toOrderHom
    ((stdSimplex.fullyFaithful.preimage
      (DiagramSimplices.homLeft ((relativeNerveToDiagramSimplices F).map
        (c.map (homOfLE (RelativeNerve.prefixIndex_le i)))))).toOrderHom
          (Fin.last (c.obj (RelativeNerve.prefixIndex (j := j) i)).dim))).val = _
  erw [hg, stdSimplex.fullyFaithful.preimage_map]
  exact congrArg (fun f : ⦋(c.obj (RelativeNerve.prefixIndex (j := j) i)).dim⦌ ⟶ ⦋c.right.dim⦌ ↦
    (f.toOrderHom (Fin.last (c.obj (RelativeNerve.prefixIndex (j := j) i)).dim)).val)
    ((CategoryOfSimplices.ordinalMap_comp _ _).symm.trans (congrArg CategoryOfSimplices.ordinalMap hc))

private theorem relativeValue_eq_of_restrict {m n l : ℕ} {x : Simplex F m}
    (y : Simplex F n) (a : ⦋m⦌ ⟶ ⦋n⦌) (h : x = y.restrict a) (b : ⦋l⦌ ⟶ ⦋m⦌) :
    HEq (stdSimplex.map b ≫ x.value (Fin.last m))
      (stdSimplex.map (b ≫ prefixRestriction a (Fin.last m)) ≫ y.value (a.toOrderHom (Fin.last m))) := by
  subst x
  exact heq_of_eq (Functor.map_comp_assoc _ _ _ _).symm

/-- Evaluating a chain of relative simplices via their top stages and
transported last vertices is the last-vertex map of the relative nerve. -/
@[reassoc]
theorem relativeNerveToDiagramSimplices_lastVertex (F : C ⥤ SSet.{u}) :
    nerveMap (relativeNerveToDiagramSimplices F) ≫ diagramSimplicesToRelativeNerve F =
      categoryOfSimplicesLastVertex (relativeNerve F) := by
  ext d c
  rcases d with ⟨⟨n⟩⟩
  let c : ComposableArrows (CategoryOfSimplices (relativeNerve F)) n := c
  refine RelativeNerve.relativeSimplex_ext ?_ (fun j ↦ ?_)
  · exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (comparison_lastVertex_projection F) (op ⦋n⦌)) c
  · let a := CategoryOfSimplices.ordinalMap (CategoryOfSimplices.toLast c j)
    let b := RelativeNerve.stageFlag (c ⋙ relativeNerveToDiagramSimplices F) j
    let flag : ⦋n⦌ ⟶ ⦋c.right.dim⦌ := SimplexCategory.mkHom (CategoryOfSimplices.chainLastVertices c)
    have hy : (categoryOfSimplicesLastVertex (relativeNerve F)).app (op ⦋n⦌) c =
        (relativeData c.right).restrict flag :=
      (yonedaEquiv_naturality flag c.right.simplex).symm
    change HEq (stdSimplex.map b ≫ (relativeData (c.obj j)).value (Fin.last (c.obj j).dim))
      (((categoryOfSimplicesLastVertex (relativeNerve F)).app (op ⦋n⦌) c : Simplex F n).value j)
    rw [hy]
    have h := (CategoryOfSimplices.simplex_map_ordinalMap (CategoryOfSimplices.toLast c j)).symm
    exact (relativeValue_eq_of_restrict (relativeData c.right) a h b).trans
      (heq_of_eq (congrArg (fun f ↦ stdSimplex.{u}.map f ≫ (relativeData c.right).value (flag.toOrderHom j))
        (comparisonFlag c j)))

/-- The comparison from the nerve of the category of stage simplices to the
relative nerve is a geometric weak equivalence, for arbitrary simplicial sets
as diagram values. -/
theorem simplicialGeometricWeakEquivalences_diagramSimplicesToRelativeNerve (F : C ⥤ SSet.{u}) :
    simplicialGeometricWeakEquivalences (diagramSimplicesToRelativeNerve F) := by
  let L := toKanHomotopyCategory.{u}
  let f := diagramSimplicesToRelativeNerve F
  let g := nerveMap (relativeNerveToDiagramSimplices F)
  let e := nerveMap (CategoryOfSimplices.map f)
  have hg : IsIso (L.map g ≫ L.map f) := by
    rw [← Functor.map_comp, relativeNerveToDiagramSimplices_lastVertex]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex _)
  have he : IsIso (L.map e ≫ L.map g) := by
    rw [← Functor.map_comp]
    change IsIso (L.map (nerveMap (CategoryOfSimplices.map f ⋙ relativeNerveToDiagramSimplices F)))
    rw [map_nerveMap_eq_of_natTrans L (fun _ _ k hk ↦
        isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hk)
        (comparisonToLastObject F),
      nerveLastObject_eq_lastVertex]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_categoryOfSimplicesLastVertex _)
  have : Mono (L.map g) := mono_of_mono_fac (rfl : L.map g ≫ L.map f = _)
  have : IsSplitEpi (L.map g) := ⟨⟨⟨inv (L.map e ≫ L.map g) ≫ L.map e, by simp⟩⟩⟩
  have : IsIso (L.map g) := isIso_of_mono_of_isSplitEpi _
  exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).2
    (IsIso.of_isIso_comp_left (L.map g) (L.map f))

/-- The relative nerve of an ordinary filtered diagram maps by a geometric
weak equivalence to the vertex of its actual colimit cocone. -/
theorem simplicialGeometricWeakEquivalences_relativeNerveCoconeMap_of_isColimit
    [CategoryTheory.IsFiltered C] {c : Cocone F} (hc : IsColimit c) :
    simplicialGeometricWeakEquivalences (relativeNerveCoconeMap c.ι) := by
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map]
  let f := diagramSimplicesToRelativeNerve F
  let g := relativeNerveCoconeMap c.ι
  have : IsIso (toKanHomotopyCategory.map f) :=
    isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_diagramSimplicesToRelativeNerve F)
  have : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map g) := by
    rw [← Functor.map_comp, diagramSimplicesToRelativeNerve_coconeMap]
    exact isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences _
      (simplicialGeometricWeakEquivalences_diagramSimplicesLastVertex_of_isColimit hc)
  exact IsIso.of_isIso_comp_left (toKanHomotopyCategory.map f) (toKanHomotopyCategory.map g)

end

end HigherToposTheory
