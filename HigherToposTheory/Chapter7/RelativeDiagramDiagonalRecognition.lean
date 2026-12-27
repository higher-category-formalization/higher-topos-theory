module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
public import HigherToposTheory.Chapter7.RelativeDiagramCoreBaseChange
public import HigherToposTheory.Chapter3.BisimplicialJoyalDiagonal
import HigherToposTheory.Chapter2.ProductSimplexTests
import HigherToposTheory.Chapter3.MarkedStrongHomotopy
import all HigherToposTheory.Chapter4.CategoricalEquivalenceSimplexTests
import HigherToposTheory.Chapter5.PresentableSectionLocalization
import all HigherToposTheory.Chapter6.ToposFibrations
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose

/-! A printed Cartesian mapping simplex gives a coherent comparison from its
last-vertex diagram values into the actual Cartesian relative cores over a standard
base simplex. Diagonal evaluation recovers the original comparison map. In each
base degree, last-vertex evaluation on the Cartesian sections identifies the row
comparison as a categorical equivalence. Strict base change then gives the
categorical equivalence of diagonal evaluation over an arbitrary base. -/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.BisimplicialDiagonal
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

open LeanFormalizations.CompleteSegalSpaces

variable {n : ℕ} (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u})

set_option backward.isDefEq.respectTransparency false in
/-- Keep the base simplex fixed in the inner direction, with diagrams in the
last vertex's value in that direction. -/
@[expose] def cartesianMappingSimplexRows : BisimplicialDiagonal.Diagram.{u} where
  obj m :=
    { obj k := Σ b : m.unop ⟶ ⦋n⦌, (D.obj (op (mappingSimplexLastVertex b))).obj k
      map r := ↾fun ⟨b, x⟩ ↦ ⟨b, (D.obj _).map r x⟩
      map_id k := by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, x⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        change (D.obj (op (mappingSimplexLastVertex b))).map (𝟙 k) x = x
        rw [CategoryTheory.Functor.map_id]
        rfl
      map_comp {k k' k''} r s := by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, x⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        change (D.obj (op (mappingSimplexLastVertex b))).map (r ≫ s) x =
          (D.obj _).map s ((D.obj _).map r x)
        rw [CategoryTheory.Functor.map_comp]
        rfl }
  map r :=
    { app k := ↾fun ⟨b, x⟩ ↦
        ⟨r.unop ≫ b, (D.map (cartesianMappingSimplexLastVertexMap r b)).app k x⟩
      naturality k k' s := by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, x⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        exact (D.map (cartesianMappingSimplexLastVertexMap r b)).naturality_apply s x }
  map_id m := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    refine Sigma.ext (Category.id_comp b) (heq_of_eq ?_)
    have h : cartesianMappingSimplexLastVertexMap (𝟙 m) b = 𝟙 _ := Subsingleton.elim _ _
    change (D.map (cartesianMappingSimplexLastVertexMap (𝟙 m) b)).app k x = x
    rw [h, D.map_id]
    rfl
  map_comp {m m' m''} r s := by
    refine NatTrans.ext (funext ?_)
    intro k
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    refine Sigma.ext (Category.assoc s.unop r.unop b) (heq_of_eq ?_)
    have h : cartesianMappingSimplexLastVertexMap (r ≫ s) b =
        cartesianMappingSimplexLastVertexMap r b ≫
          cartesianMappingSimplexLastVertexMap s (r.unop ≫ b) := Subsingleton.elim _ _
    change (D.map (cartesianMappingSimplexLastVertexMap (r ≫ s) b)).app k x =
      (D.map (cartesianMappingSimplexLastVertexMap s (r.unop ≫ b))).app k
        ((D.map (cartesianMappingSimplexLastVertexMap r b)).app k x)
    rw [h, D.map_comp]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal of the last-vertex rows is the original Cartesian mapping simplex. -/
@[expose]
def cartesianMappingSimplexRowsDiagonalIso :
    diagonal.obj (cartesianMappingSimplexRows D) ≅ cartesianMappingSimplex D :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro m m' r
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    refine Sigma.ext rfl (heq_of_eq ?_)
    exact ((D.map (cartesianMappingSimplexLastVertexMap r b)).naturality_apply r x).symm)

set_option backward.isDefEq.respectTransparency false in
/-- The diagonal identification keeps the base and last-fibre coordinates. -/
@[simp] theorem cartesianMappingSimplexRowsDiagonalIso_hom_app (m : SimplexCategoryᵒᵖ) :
    (cartesianMappingSimplexRowsDiagonalIso D).hom.app m =
      𝟙 ((cartesianMappingSimplex D).obj m) := rfl

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexGrid {m : SimplexCategory} (b : m ⟶ ⦋n⦌) :
    D.obj (op (mappingSimplexLastVertex b)) ⊗ stdSimplex.obj m ⟶ cartesianMappingSimplex D :=
  cartesianMappingSimplexFinalProductMap (b.toOrderHom.toFunctor.op ⋙ D) ≫
    cartesianMappingSimplexMap D b

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexGrid_app {m : SimplexCategory} (b : m ⟶ ⦋n⦌)
    (k : SimplexCategoryᵒᵖ) (x : (D.obj (op (mappingSimplexLastVertex b))).obj k)
    (z : (stdSimplex.{u}.obj m).obj k) :
    (mappingSimplexGrid D b).app k (x, z) =
      ⟨stdSimplex.objEquiv z ≫ b,
        (D.map (cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv z).op b)).app k x⟩ := by
  dsimp only [mappingSimplexGrid, NatTrans.comp_app, types_comp_apply]
  let Da := b.toOrderHom.toFunctor.op ⋙ D
  let x' : (Da.obj (op (Fin.last m.len))).obj k := x
  change (cartesianMappingSimplexMap D b).app k
      ((cartesianMappingSimplexFinalProductMap Da).app k (x', z)) = _
  rw [cartesianMappingSimplexFinalProductMap_app Da k x' z]
  let a := stdSimplex.objEquiv z
  change (cartesianMappingSimplexMap D b).app k
      ⟨a, (D.map _).app k x⟩ = _
  congr 2

set_option backward.isDefEq.respectTransparency false in
private def relativeDiagramCoreGridIntro {E B K : SSet.{u}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) {m : SimplexCategory} {b : stdSimplex.obj m ⟶ B}
    (g : K ⊗ stdSimplex.obj m ⟶ E) (hbase : g ≫ p = snd _ _ ≫ b)
    (hcart : ∀ (a : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj m) (k : K _⦋0⦌),
      IsCartesianEdge p (lift (SSet.const k) a ≫ g)) :
    stdSimplex.obj m ⟶ relativeDiagramCore p K := by
  have h : curry g ≫ (ihom K).map p = b ≫ curry (snd K B) := by
    apply uncurry_injective
    rw [uncurry_natural_right, uncurry_curry, uncurry_natural_left, uncurry_curry,
      whiskerLeft_snd, hbase]
  let l : stdSimplex.obj m ⟶ leftFibrationCotensor p K := pullback.lift (curry g) b h
  have hl : l ≫ relativeDiagramForgetBase p K = curry g := pullback.lift_fst _ _ _
  refine Subcomplex.lift l (range_le_cartesianEdgeSubcomplex l fun a ↦ ?_)
  apply (isCartesianEdge_relativeDiagrams_iff hp K _).2
  intro k
  rw [Category.assoc, reassoc_of% hl, comp_evalAtVertex, uncurry_curry,
    ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id]
  exact hcart a k

@[reassoc]
private theorem relativeDiagramCoreGridIntro_fst {E B K : SSet.{u}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) {m : SimplexCategory} {b : stdSimplex.obj m ⟶ B}
    (g : K ⊗ stdSimplex.obj m ⟶ E) (hbase) (hcart) :
    relativeDiagramCoreGridIntro hp (b := b) g hbase hcart ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
        relativeDiagramForgetBase p K = curry g := by
  rw [← Category.assoc, relativeDiagramCoreGridIntro, Subcomplex.lift_ι]
  exact pullback.lift_fst _ _ _

@[reassoc]
private theorem relativeDiagramCoreGridIntro_base {E B K : SSet.{u}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) {m : SimplexCategory} {b : stdSimplex.obj m ⟶ B}
    (g : K ⊗ stdSimplex.obj m ⟶ E) (hbase) (hcart) :
    relativeDiagramCoreGridIntro hp (b := b) g hbase hcart ≫ relativeDiagramCoreBase p K = b := by
  rw [relativeDiagramCoreBase, ← Category.assoc, relativeDiagramCoreGridIntro, Subcomplex.lift_ι]
  exact pullback.lift_snd _ _ _

private theorem relativeDiagramCore_hom_ext {T E B K : SSet.{u}} {p : E ⟶ B}
    {f g : T ⟶ relativeDiagramCore p K}
    (hfst : f ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
        relativeDiagramForgetBase p K =
      g ≫ (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι ≫
        relativeDiagramForgetBase p K)
    (hbase : f ≫ relativeDiagramCoreBase p K = g ≫ relativeDiagramCoreBase p K) : f = g := by
  apply (cancel_mono (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι).1
  exact pullback.hom_ext (by simpa only [Category.assoc] using hfst)
    (by simpa only [Category.assoc] using hbase)

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
private theorem mappingSimplexGrid_restrict {m m' : SimplexCategoryᵒᵖ}
    (r : m ⟶ m') (b : m.unop ⟶ ⦋n⦌) :
    D.map (cartesianMappingSimplexLastVertexMap r b) ▷ stdSimplex.obj m'.unop ≫
        mappingSimplexGrid D (r.unop ≫ b) =
      D.obj (op (mappingSimplexLastVertex b)) ◁ stdSimplex.map r.unop ≫
        mappingSimplexGrid D b := by
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  rintro ⟨x, z⟩
  let a := stdSimplex.objEquiv z
  let z' := (stdSimplex.map r.unop).app k z
  have h : stdSimplex.objEquiv z' = a ≫ r.unop := by
    change stdSimplex.objEquiv ((stdSimplex.map r.unop).app k (stdSimplex.objEquiv.symm a)) = _
    rw [← stdSimplex.objEquiv_symm_comp, Equiv.apply_symm_apply]
  change (mappingSimplexGrid D (r.unop ≫ b)).app k
      ((D.map (cartesianMappingSimplexLastVertexMap r b)).app k x, z) =
    (mappingSimplexGrid D b).app k (x, z')
  rw [mappingSimplexGrid_app, mappingSimplexGrid_app]
  refine Sigma.ext (show a ≫ r.unop ≫ b = stdSimplex.objEquiv z' ≫ b by
    rw [h, Category.assoc]) ?_
  have ht : cartesianMappingSimplexLastVertexMap r b ≫
        cartesianMappingSimplexLastVertexMap a.op (r.unop ≫ b) =
      cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv z').op b := Subsingleton.elim _ _
  change HEq ((D.map (cartesianMappingSimplexLastVertexMap a.op (r.unop ≫ b))).app k
    ((D.map (cartesianMappingSimplexLastVertexMap r b)).app k x)) _
  rw [← types_comp_apply, ← NatTrans.comp_app, ← D.map_comp]
  exact heq_of_eq (by rw [ht]; rfl)

variable {E : SSet.{u}} {p : E ⟶ Δ[n]} (hp : IsCartesianFibration p)
  {q : cartesianMappingSimplex D ⟶ E} (hq : IsCartesianMappingSimplexQuasiEquivalence D p q)

set_option backward.isDefEq.respectTransparency false in
include hq in
private theorem mappingSimplexGrid_overBase {m : SimplexCategory} (b : m ⟶ ⦋n⦌) :
    mappingSimplexGrid D b ≫ q ≫ p = snd _ _ ≫ stdSimplex.map b := by
  rw [hq.overBase]
  dsimp only [mappingSimplexGrid]
  rw [Category.assoc, (isPullback_cartesianMappingSimplexMap D b).w,
    ← Category.assoc, cartesianMappingSimplexFinalProductMap_projection]
  rfl

set_option backward.isDefEq.respectTransparency false in
include hq in
private theorem mappingSimplexGrid_cartesian {m : SimplexCategory} (b : m ⟶ ⦋n⦌)
    (a : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj m)
    (v : (D.obj (op (mappingSimplexLastVertex b))) _⦋0⦌) :
    IsCartesianEdge p (lift (SSet.const v) a ≫ mappingSimplexGrid D b ≫ q) := by
  let Db := b.toOrderHom.toFunctor.op ⋙ D
  let e : (Δ[1] : SSet.{u}) ⟶ (D.obj (op (mappingSimplexLastVertex b))) ⊗ stdSimplex.obj m :=
    lift (SSet.const v) a
  have he : e ≫ cartesianMappingSimplexFinalProductMap Db ∈ cartesianMappingSimplexMarkedEdges Db := by
    let M := MarkedSSet.markedCartesianMappingSimplexFinalProductMap Db
    change e ≫ M.hom ∈ (markedCartesianMappingSimplex Db).marked
    apply M.map_mem
    exact ⟨⟨v, (lift_fst _ _).symm⟩, trivial⟩
  rw [← Category.assoc]
  apply hq.carriesMarked
  rw [mappingSimplexGrid, ← Category.assoc]
  exact cartesianMappingSimplexMap_marked D b he

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexCoreGrid {m : SimplexCategory} {K : SSet.{u}}
    (b : m ⟶ ⦋n⦌) (j : K ⟶ D.obj (op (mappingSimplexLastVertex b))) :
    stdSimplex.obj m ⟶ relativeDiagramCore p K :=
  relativeDiagramCoreGridIntro hp (b := stdSimplex.map b)
    ((j ▷ stdSimplex.obj m) ≫ mappingSimplexGrid D b ≫ q)
    (by rw [Category.assoc, Category.assoc, mappingSimplexGrid_overBase D hq, whiskerRight_snd_assoc])
    (by
      intro a k
      rw [← Category.assoc, lift_whiskerRight, SSet.const_comp]
      exact mappingSimplexGrid_cartesian D hq b a (j.app (op ⦋0⦌) k))

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexCoreGrid_shape {m : SimplexCategory} {K L : SSet.{u}}
    (b : m ⟶ ⦋n⦌) (j : K ⟶ D.obj (op (mappingSimplexLastVertex b))) (f : L ⟶ K) :
    mappingSimplexCoreGrid D hp hq b (f ≫ j) =
      mappingSimplexCoreGrid D hp hq b j ≫ relativeDiagramCoreRestrict hp f := by
  apply relativeDiagramCore_hom_ext
  · simp only [mappingSimplexCoreGrid, Category.assoc,
      relativeDiagramCoreRestrict_ι_assoc, leftFibrationCotensorMap_fst]
    change relativeDiagramCoreGridIntro _ _ _ _ ≫ _ ≫ _ =
      relativeDiagramCoreGridIntro _ _ _ _ ≫ _ ≫ relativeDiagramForgetBase p K ≫ (pre f).app E
    rw [relativeDiagramCoreGridIntro_fst_assoc, relativeDiagramCoreGridIntro_fst,
      comp_whiskerRight, Category.assoc, curry_pre_app]
  · simp only [Category.assoc, relativeDiagramCoreRestrict_base, mappingSimplexCoreGrid,
      relativeDiagramCoreGridIntro_base]

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexCoreGrid_precompose {m m' : SimplexCategoryᵒᵖ} {K : SSet.{u}}
    (r : m ⟶ m') (b : m.unop ⟶ ⦋n⦌) (j : K ⟶ D.obj (op (mappingSimplexLastVertex b))) :
    stdSimplex.map r.unop ≫ mappingSimplexCoreGrid D hp hq b j =
      mappingSimplexCoreGrid D hp hq (r.unop ≫ b)
        (j ≫ D.map (cartesianMappingSimplexLastVertexMap r b)) := by
  apply relativeDiagramCore_hom_ext
  · rw [Category.assoc]
    simp only [mappingSimplexCoreGrid, relativeDiagramCoreGridIntro_fst]
    rw [← curry_natural_left, comp_whiskerRight]
    simp only [Category.assoc]
    rw [MonoidalCategory.whisker_exchange_assoc, mappingSimplexGrid_restrict_assoc]
  · simp only [Category.assoc, mappingSimplexCoreGrid, relativeDiagramCoreGridIntro_base,
      CategoryTheory.Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
/-- A printed Cartesian mapping-simplex comparison supplies a rectangular family of
Cartesian diagrams in the original total for every base simplex. -/
def cartesianMappingSimplexRowsComparison :
    cartesianMappingSimplexRows D ⟶
      transposeSimplicialSpace (relativeDiagramCoreSimplicialDiagram hp) where
  app m :=
    { app k := ↾fun ⟨b, x⟩ ↦ SSet.yonedaEquiv
        (n := m.unop) (X := relativeDiagramCore p (stdSimplex.obj k.unop))
        (mappingSimplexCoreGrid D hp hq b (SSet.yonedaEquiv.symm x))
      naturality k k' r := by
        apply ConcreteCategory.hom_ext
        rintro ⟨b, x⟩
        change SSet.yonedaEquiv (mappingSimplexCoreGrid D hp hq b
          (SSet.yonedaEquiv.symm ((D.obj _).map r x))) =
            (relativeDiagramCoreRestrict hp (stdSimplex.map r.unop)).app _
              (SSet.yonedaEquiv (mappingSimplexCoreGrid D hp hq b (SSet.yonedaEquiv.symm x)))
        have hr := SSet.yonedaEquiv_symm_naturality_left r.unop x
        rw [Quiver.Hom.op_unop] at hr
        rw [← hr, mappingSimplexCoreGrid_shape, SSet.yonedaEquiv_comp] }
  naturality m m' r := by
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    rintro ⟨b, x⟩
    let f := D.map (cartesianMappingSimplexLastVertexMap r b)
    change SSet.yonedaEquiv (mappingSimplexCoreGrid D hp hq (r.unop ≫ b)
      (SSet.yonedaEquiv.symm (f.app k x))) =
      (relativeDiagramCore p (stdSimplex.obj k.unop)).map r
        (SSet.yonedaEquiv (mappingSimplexCoreGrid D hp hq b (SSet.yonedaEquiv.symm x)))
    have hf : SSet.yonedaEquiv.symm (f.app k x) = SSet.yonedaEquiv.symm x ≫ f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hf, ← mappingSimplexCoreGrid_precompose]
    exact (SSet.yonedaEquiv_naturality r.unop _).symm

set_option backward.isDefEq.respectTransparency false in
/-- Transposition preserves the diagonal, by naturality between its two operators. -/
def diagonalTransposeIso (F : BisimplicialDiagonal.Diagram.{u}) :
    diagonal.obj (transposeSimplicialSpace F) ≅ diagonal.obj F :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro m n r
    change (F.obj m).map r ≫ (F.map r).app n = (F.map r).app m ≫ (F.obj n).map r
    exact (F.map r).naturality r)

set_option backward.isDefEq.respectTransparency false in
private theorem relativeDiagramCoreGridIntro_evaluation {E B : SSet.{u}} {p : E ⟶ B}
    (hp : IsCartesianFibration p) {m : SimplexCategory} {b : stdSimplex.obj m ⟶ B}
    (g : stdSimplex.obj m ⊗ stdSimplex.obj m ⟶ E) (hbase) (hcart) :
    (relativeDiagramCoreDiagonalEvaluation hp).app (op m)
        (SSet.yonedaEquiv (X := relativeDiagramCore p (stdSimplex.obj m))
          (relativeDiagramCoreGridIntro hp (b := b) g hbase hcart)) =
      SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ g) := by
  let l := relativeDiagramCoreGridIntro hp (b := b) g hbase hcart
  let c := (relativeDiagramCoreToCotensor hp).app (op m)
  let y : ((ihom (stdSimplex.obj m)).obj E).obj (op m) := c.app (op m) (SSet.yonedaEquiv l)
  have hy : SSet.yonedaEquiv.symm y = curry g := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change SSet.yonedaEquiv (l ≫ c) = _
    exact congrArg SSet.yonedaEquiv (relativeDiagramCoreGridIntro_fst _ _ _ _)
  let i := stdSimplex.objEquiv.symm (𝟙 m)
  change (uncurry (SSet.yonedaEquiv.symm y)).app (op m) (i, i) = _
  rw [hy, uncurry_curry]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The coherent comparison on the diagonal evaluates to the original map of
Cartesian mapping simplices, with its original last vertex and total. -/
theorem cartesianMappingSimplexRowsComparison_evaluation :
    diagonal.map (cartesianMappingSimplexRowsComparison D hp hq) ≫
        (diagonalTransposeIso (relativeDiagramCoreSimplicialDiagram hp)).hom ≫
          relativeDiagramCoreDiagonalEvaluation hp =
      (cartesianMappingSimplexRowsDiagonalIso D).hom ≫ q := by
  apply NatTrans.ext
  funext m
  apply ConcreteCategory.hom_ext
  rintro ⟨b, x⟩
  let j := SSet.yonedaEquiv.symm x
  change (relativeDiagramCoreDiagonalEvaluation hp).app m
    (SSet.yonedaEquiv (X := relativeDiagramCore p (stdSimplex.obj m.unop))
      (mappingSimplexCoreGrid D hp hq b j)) = q.app m ⟨b, x⟩
  unfold mappingSimplexCoreGrid
  rw [relativeDiagramCoreGridIntro_evaluation]
  let i := stdSimplex.objEquiv.symm (𝟙 m.unop)
  have hj : j.app m i = x := Equiv.apply_symm_apply SSet.yonedaEquiv x
  change q.app m ((mappingSimplexGrid D b).app m (j.app m i, i)) = q.app m ⟨b, x⟩
  rw [mappingSimplexGrid_app, hj]
  congr 1
  refine Sigma.ext (show stdSimplex.objEquiv i ≫ b = b by simp [i]) ?_
  have hId : cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv i).op b = 𝟙 _ :=
    Subsingleton.elim _ _
  change HEq ((D.map (cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv i).op b)).app m x) x
  rw [hId, D.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The categorical-equivalence test for the original evaluation reduces to its
strict pullbacks along standard simplices of the original base. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation_of_stdSimplex
    (h : ∀ (n : ℕ) {X : SSet.{u}} {p : X ⟶ Δ[n]} (hp : IsCartesianFibration p),
      categoricalEquivalences (relativeDiagramCoreDiagonalEvaluation hp))
    {E B : SSet.{u}} {q : E ⟶ B} (hq : IsCartesianFibration q) :
    categoricalEquivalences (relativeDiagramCoreDiagonalEvaluation hq) := by
  rw [← SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  let e := relativeDiagramCoreDiagonalEvaluation hq
  apply categoricalEquivalence_of_baseChangeMap_simplex_tests e q
  intro n b
  rw [SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences]
  let P := IsPullback.of_hasPullback q b
  let hq' := isCartesianFibration_of_isPullback P hq
  let a := BisimplicialDiagonal.diagonal.map (relativeDiagramCoreSimplicialBaseChange P hq)
  have P' : IsPullback a (relativeDiagramCoreDiagonalProjection hq') (e ≫ q) b := by
    rw [relativeDiagramCoreDiagonalEvaluation_comp hq]
    exact isPullback_relativeDiagramCoreDiagonalBaseChange P hq
  have ha : P'.isoPullback.hom ≫ baseChangeMap (r := e) (p := e ≫ q) rfl b =
      relativeDiagramCoreDiagonalEvaluation hq' := by
    apply pullback.hom_ext
    · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, P'.isoPullback_hom_fst]
      exact relativeDiagramCoreDiagonalEvaluation_baseChange P hq
    · rw [Category.assoc, baseChangeMap_snd, P'.isoPullback_hom_snd,
        relativeDiagramCoreDiagonalEvaluation_comp]
  apply categoricalEquivalences.of_precomp P'.isoPullback.hom _
    (categoricalEquivalences.of_isIso _)
  rw [ha]
  exact h n hq'

set_option backward.isDefEq.respectTransparency false in
/-- It suffices to establish degreewise categorical equivalence for one coherent
mapping-simplex comparison over each standard simplex. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation_of_mappingSimplexRows
    (h : ∀ (n : ℕ) {X : SSet.{u}} {p : X ⟶ Δ[n]} (hp : IsCartesianFibration p),
      ∃ (D : (Fin (n + 1))ᵒᵖ ⥤ SSet.{u}) (q : cartesianMappingSimplex D ⟶ X)
        (hq : IsCartesianMappingSimplexQuasiEquivalence D p q),
        ∀ m, categoricalEquivalences ((cartesianMappingSimplexRowsComparison D hp hq).app m))
    {X B : SSet.{u}} {p : X ⟶ B} (hp : IsCartesianFibration p) :
    categoricalEquivalences (relativeDiagramCoreDiagonalEvaluation hp) := by
  apply categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation_of_stdSimplex _ hp
  intro n X p hp
  obtain ⟨D, q, hq, hrows⟩ := h n hp
  let a := diagonal.map (cartesianMappingSimplexRowsComparison D hp hq)
  let t := diagonalTransposeIso (relativeDiagramCoreSimplicialDiagram hp)
  have ha : categoricalEquivalences (a ≫ t.hom) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_diagonal_of_objectwise _ hrows) (categoricalEquivalences.of_isIso _)
  apply categoricalEquivalences.of_precomp _ _ ha
  rw [Category.assoc, cartesianMappingSimplexRowsComparison_evaluation]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalence_cartesianMappingSimplexQuasiEquivalence hq)

section RowDecomposition

open MarkedSSet

variable {E B : SSet.{u}} {p : E ⟶ B} (hp : IsCartesianFibration p)

private abbrev flatRow {L : SSet.{u}} (b : L ⟶ B) : SSet.{u} :=
  flatMapOver (MarkedSSetOver.mk (sharp.obj L) b)
    (MarkedSSetOver.mk (MarkedSSet.natural p hp) p)

private abbrev flatRowFamily {K L : SSet.{u}} (b : L ⟶ B) :=
  flatMapOverEquiv K (MarkedSSetOver.mk (sharp.obj L) b)
    (MarkedSSetOver.mk (MarkedSSet.natural p hp) p)

set_option backward.isDefEq.respectTransparency false in
private def flatRowGridIntro {m : SimplexCategory} {K : SSet.{u}}
    (b : stdSimplex.obj m ⟶ B) (f : K ⟶ flatRow hp b) :
    stdSimplex.obj m ⟶ relativeDiagramCore p K := by
  let φ := flatRowFamily (K := K) hp b f
  refine relativeDiagramCoreGridIntro hp (b := b) φ.1.hom
    (congrArg MarkedSSet.Hom.hom φ.2) ?_
  intro a v
  exact φ.1.map_mem (e := lift (SSet.const v) a)
    ⟨⟨v, (lift_fst _ _).symm⟩, trivial⟩

set_option backward.isDefEq.respectTransparency false in
private theorem flatRowGridIntro_naturality {m : SimplexCategory} {K L : SSet.{u}}
    (b : stdSimplex.obj m ⟶ B) (f : K ⟶ flatRow hp b) (j : L ⟶ K) :
    flatRowGridIntro hp b (j ≫ f) =
      flatRowGridIntro hp b f ≫ relativeDiagramCoreRestrict hp j := by
  apply relativeDiagramCore_hom_ext
  · rw [Category.assoc, relativeDiagramCoreRestrict_ι_assoc, leftFibrationCotensorMap_fst]
    change flatRowGridIntro hp b (j ≫ f) ≫ _ ≫ _ =
      flatRowGridIntro hp b f ≫ _ ≫ relativeDiagramForgetBase p K ≫ (pre j).app E
    simp only [flatRowGridIntro, relativeDiagramCoreGridIntro_fst_assoc, relativeDiagramCoreGridIntro_fst]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_pre_app, uncurry_curry]
    exact congrArg MarkedSSet.Hom.hom (flatMapOverEquiv_comp_parameter _ _ j f)
  · simp only [Category.assoc, relativeDiagramCoreRestrict_base, flatRowGridIntro,
      relativeDiagramCoreGridIntro_base]

set_option backward.isDefEq.respectTransparency false in
private def flatRowInclusion {m : SimplexCategory} (b : stdSimplex.obj m ⟶ B) :
    flatRow hp b ⟶ (transposeSimplicialSpace (relativeDiagramCoreSimplicialDiagram hp)).obj (op m)
    where
  app k := ↾fun x ↦ SSet.yonedaEquiv (n := m) (X := relativeDiagramCore p (stdSimplex.obj k.unop))
    (flatRowGridIntro hp b (SSet.yonedaEquiv.symm x))
  naturality k k' r := by
    apply ConcreteCategory.hom_ext
    intro x
    change SSet.yonedaEquiv (flatRowGridIntro hp b
      (SSet.yonedaEquiv.symm ((flatRow hp b).map r x))) =
        (relativeDiagramCoreRestrict hp (stdSimplex.map r.unop)).app _
          (SSet.yonedaEquiv (flatRowGridIntro hp b (SSet.yonedaEquiv.symm x)))
    have hr := SSet.yonedaEquiv_symm_naturality_left r.unop x
    rw [Quiver.Hom.op_unop] at hr
    rw [← hr, flatRowGridIntro_naturality, SSet.yonedaEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem flatRowGridIntro_surjective {m : SimplexCategory} {K : SSet.{u}}
    (l : stdSimplex.obj m ⟶ relativeDiagramCore p K) :
    ∃ (b : stdSimplex.obj m ⟶ B) (f : K ⟶ flatRow hp b), flatRowGridIntro hp b f = l := by
  let b := l ≫ relativeDiagramCoreBase p K
  let ι := (cartesianEdgeSubcomplex (leftFibrationCotensorProjection p K)).ι
  let c := l ≫ ι ≫ relativeDiagramForgetBase p K
  let g := uncurry c
  have hbase : g ≫ p = snd _ _ ≫ b := by
    have w : c ≫ (ihom K).map p = b ≫ curry (snd K B) := by
      change (l ≫ ι ≫ relativeDiagramForgetBase p K) ≫ (ihom K).map p = _
      simp only [Category.assoc]
      exact congrArg (l ≫ ι ≫ ·) pullback.condition
    rw [← uncurry_natural_right, w, uncurry_natural_left, uncurry_curry, whiskerLeft_snd]
  have hcart (a : (Δ[1] : SSet.{u}) ⟶ stdSimplex.obj m) (v : K _⦋0⦌) :
      IsCartesianEdge p (lift (SSet.const v) a ≫ g) := by
    have h := (isCartesianEdge_relativeDiagrams_iff hp K _).1
      (isCartesianEdge_comp_cartesianEdgeSubcomplex_ι (a ≫ l)) v
    rw [Category.assoc, Category.assoc] at h
    change IsCartesianEdge p (a ≫ c ≫ evalAtVertex v E) at h
    rw [comp_evalAtVertex, ← Category.assoc, comp_lift, SSet.comp_const, Category.comp_id] at h
    exact h
  let φ : flat.obj K ⊗ sharp.obj (stdSimplex.obj m) ⟶ MarkedSSet.natural p hp :=
    ⟨g, fun {e} he ↦ by
      obtain ⟨v, hv⟩ := he.1
      let a := e ≫ snd K (stdSimplex.obj m)
      have heq : e = lift (SSet.const v) a := CartesianMonoidalCategory.hom_ext _ _
        (hv.symm.trans (lift_fst _ _).symm) (lift_snd _ _).symm
      change IsCartesianEdge p (e ≫ g)
      rw [heq]
      exact hcart a v⟩
  let t := flatRowFamily (K := K) hp b
  let f := t.symm ⟨φ, MarkedSSet.hom_ext hbase⟩
  refine ⟨b, f, ?_⟩
  apply relativeDiagramCore_hom_ext
  · rw [flatRowGridIntro, relativeDiagramCoreGridIntro_fst]
    change curry (t f).1.hom = c
    rw [show t f = ⟨φ, MarkedSSet.hom_ext hbase⟩ from t.apply_symm_apply _, show φ.hom = g from rfl]
    exact curry_uncurry c
  · rw [flatRowGridIntro, relativeDiagramCoreGridIntro_base]

set_option backward.isDefEq.respectTransparency false in
private def flatRowCofan {Y : SSet.{u}} {r : Y ⟶ Δ[n]} (hr : IsCartesianFibration r)
    (m : SimplexCategory) : Cofan
    (fun b : ULift.{u} (m ⟶ ⦋n⦌) ↦ flatRow hr (stdSimplex.map b.down)) :=
  Cofan.mk ((transposeSimplicialSpace (relativeDiagramCoreSimplicialDiagram hr)).obj (op m))
    fun b ↦ flatRowInclusion hr (stdSimplex.map b.down)

set_option backward.isDefEq.respectTransparency false in
private def flatRowCofanIsColimit {Y : SSet.{u}} {r : Y ⟶ Δ[n]} (hr : IsCartesianFibration r)
    (m : SimplexCategory) : IsColimit (flatRowCofan hr m) := by
  apply evaluationJointlyReflectsColimits
  intro k
  let M := (transposeSimplicialSpace (relativeDiagramCoreSimplicialDiagram hr)).obj (op m)
  let c : Cofan (fun b : ULift.{u} (m ⟶ ⦋n⦌) ↦ (flatRow hr (stdSimplex.map b.down)).obj k) :=
    Cofan.mk (M.obj k) fun b ↦ (flatRowInclusion hr (stdSimplex.map b.down)).app k
  refine (isColimitMapCoconeCofanMkEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k) _ _).2 ?_
  change IsColimit c
  refine Classical.choice ((Cofan.nonempty_isColimit_iff_bijective_fromSigma c).2 ⟨?_, ?_⟩)
  · rintro ⟨b, x⟩ ⟨b', y⟩ h
    let f := SSet.yonedaEquiv.symm x
    let g := SSet.yonedaEquiv.symm y
    have hGrid : flatRowGridIntro hr (stdSimplex.map b.down) f = flatRowGridIntro hr (stdSimplex.map b'.down) g :=
      SSet.yonedaEquiv.injective h
    have hBase := congrArg (· ≫ relativeDiagramCoreBase r (stdSimplex.obj k.unop)) hGrid
    simp only [flatRowGridIntro, relativeDiagramCoreGridIntro_base] at hBase
    have he : b = b' := ULift.ext (stdSimplex.map_injective hBase)
    subst b'
    refine Sigma.ext rfl (heq_of_eq ?_)
    apply SSet.yonedaEquiv.symm.injective
    apply (flatRowFamily hr (stdSimplex.map b.down)).injective
    apply Subtype.ext
    apply MarkedSSet.hom_ext
    apply curry_injective
    have hFst := congrArg (fun a ↦ a ≫
      (cartesianEdgeSubcomplex (leftFibrationCotensorProjection r (stdSimplex.obj k.unop))).ι ≫
        relativeDiagramForgetBase r (stdSimplex.obj k.unop)) hGrid
    simpa only [flatRowGridIntro, relativeDiagramCoreGridIntro_fst] using hFst
  · intro x
    obtain ⟨b, f, h⟩ := flatRowGridIntro_surjective hr (SSet.yonedaEquiv.symm x)
    obtain ⟨b, rfl⟩ := stdSimplex.map_surjective b
    refine ⟨⟨ULift.up b, SSet.yonedaEquiv f⟩, ?_⟩
    change SSet.yonedaEquiv
      (flatRowGridIntro hr (stdSimplex.map b) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv f))) = x
    rw [Equiv.symm_apply_apply, h]
    exact Equiv.apply_symm_apply SSet.yonedaEquiv _

end RowDecomposition

section RowEquivalence

open MarkedSSet
open PresentableSectionLocalization

variable {E : SSet.{u}} {p : E ⟶ Δ[n]} (hp : IsCartesianFibration p)
  {q : cartesianMappingSimplex D ⟶ E} (hq : IsCartesianMappingSimplexQuasiEquivalence D p q)

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexFlatRow {m : SimplexCategory} (b : m ⟶ ⦋n⦌) :
    D.obj (op (mappingSimplexLastVertex b)) ⟶ flatRow hp (stdSimplex.map b) := by
  let V := D.obj (op (mappingSimplexLastVertex b))
  let g := mappingSimplexGrid D b ≫ q
  let φ : flat.obj V ⊗ sharp.obj (stdSimplex.obj m) ⟶ MarkedSSet.natural p hp :=
    ⟨g, fun {e} he ↦ by
      obtain ⟨v, hv⟩ := he.1
      let a := e ≫ snd V (stdSimplex.obj m)
      have heq : e = lift (SSet.const v) a := CartesianMonoidalCategory.hom_ext _ _
        (hv.symm.trans (lift_fst _ _).symm) (lift_snd _ _).symm
      change IsCartesianEdge p (e ≫ g)
      change IsCartesianEdge p (e ≫ mappingSimplexGrid D b ≫ q)
      exact heq.symm ▸ mappingSimplexGrid_cartesian D hq b a v⟩
  exact (flatRowFamily hp (stdSimplex.map b)).symm
    ⟨φ, MarkedSSet.hom_ext (mappingSimplexGrid_overBase D hq b)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexFlatRow_family {m : SimplexCategory} (b : m ⟶ ⦋n⦌) :
    (flatRowFamily hp (stdSimplex.map b) (mappingSimplexFlatRow D hp hq b)).1.hom =
      mappingSimplexGrid D b ≫ q := by
  rw [mappingSimplexFlatRow, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem mappingSimplexGrid_last {m : SimplexCategory} (b : m ⟶ ⦋n⦌)
    (v : (stdSimplex.{u}.obj m) _⦋0⦌) (hv : v = stdSimplex.obj₀Equiv.symm (Fin.last m.len)) :
    lift (𝟙 _) (SSet.const v) ≫ mappingSimplexGrid D b =
      (cartesianMappingSimplexVertexFiberIso D (mappingSimplexLastVertex b)).inv ≫
        pullback.fst _ (cartesianMappingSimplexVertexMap (mappingSimplexLastVertex b)) := by
  subst v
  apply NatTrans.ext
  funext k
  apply ConcreteCategory.hom_ext
  intro x
  let z : (stdSimplex.{u}.obj m).obj k :=
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last m.len)) :
      D.obj (op (mappingSimplexLastVertex b)) ⟶ stdSimplex.obj m).app k x
  change (mappingSimplexGrid D b).app k (x, z) = _
  rw [mappingSimplexGrid_app, cartesianMappingSimplexVertexFiberIso_inv_fst_app]
  have hz : stdSimplex.objEquiv z ≫ b =
      SimplexCategory.const k.unop ⦋n⦌ (mappingSimplexLastVertex b) := rfl
  refine Sigma.ext hz ?_
  have h : cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv z).op b = 𝟙 _ :=
    Subsingleton.elim _ _
  change HEq ((D.map (cartesianMappingSimplexLastVertexMap (stdSimplex.objEquiv z).op b)).app k x) x
  rw [h, D.map_id]
  rfl

open PointwiseKanExtension in
open LeanFormalizations.Quasicategories in
set_option backward.isDefEq.respectTransparency false in
private theorem flatRowEvaluation_fst {K L : SSet.{u}} (b : L ⟶ Δ[n]) (v : L _⦋0⦌)
    (f : K ⟶ flatRow hp b) :
    f ≫ (cartesianSectionsPullbackIsoFlatMapOver p b hp).inv ≫
        cartesianSectionsEvaluation (pullback.snd p b) v ≫
        (strictFiberPullbackIso p b v).hom ≫ pullback.fst _ _ =
      lift (𝟙 K) (SSet.const v) ≫ (flatRowFamily hp b f).1.hom := by
  let C := flatRow hp b
  let F : C ⊗ L ⟶ E := (flatRowFamily hp b (𝟙 C)).1.hom
  let q' := pullback.snd p b
  let t := (cartesianSectionsPullbackIsoFlatMapOver p b hp).inv
  have hEval := comp_strictFiberSectionEvaluation_fst q' v ((f ≫ t) ≫ (cartesianSections q').ι)
  rw [strictFiberPullbackIso_hom_fst, cartesianSectionsEvaluation]
  simp only [Category.assoc] at hEval ⊢
  rw [reassoc_of% hEval]
  have h' : (sectionSpaceHomEquiv q' (𝟙 L) K ((f ≫ t) ≫ (cartesianSections q').ι)).val ≫
      pullback.fst p b = (β_ L K).hom ≫ (flatRowFamily hp b f).1.hom := by
    rw [Category.assoc, sectionSpaceHomEquiv_comp_parameter, Category.assoc]
    dsimp only [t, cartesianSectionsPullbackIsoFlatMapOver, cartesianSectionsPullbackFromFlatMapOver]
    rw [Subcomplex.lift_ι, Equiv.apply_symm_apply, pullback.lift_fst]
    change L ◁ f ≫ (β_ L C).hom ≫ F = _
    rw [BraidedCategory.braiding_naturality_right_assoc]
    have hf := congrArg MarkedSSet.Hom.hom (flatMapOverEquiv_comp_parameter
      (MarkedSSetOver.mk (sharp.obj L) b) (MarkedSSetOver.mk (MarkedSSet.natural p hp) p) f (𝟙 C))
    rw [Category.comp_id] at hf
    exact congrArg ((β_ L K).hom ≫ ·) hf.symm
  simp only [Category.assoc] at h'
  rw [h', ← Category.assoc]
  congr 1

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_mappingSimplexFlatRow {m : SimplexCategory}
    (b : m ⟶ ⦋n⦌) : categoricalEquivalences (mappingSimplexFlatRow D hp hq b) := by
  let β := stdSimplex.map b
  let v := stdSimplex.obj₀Equiv.symm (Fin.last m.len)
  let i := mappingSimplexLastVertex b
  let f := mappingSimplexFlatRow D hp hq b
  let s := (cartesianSectionsPullbackIsoFlatMapOver p β hp).inv
  let k := (strictFiberPullbackIso p β v).hom
  let ev := cartesianSectionsEvaluation (pullback.snd p β) v
  have hpoint : (SSet.const (β.app (op ⦋0⦌) v) : Δ[0] ⟶ Δ[n]) =
      cartesianMappingSimplexVertexMap i := by
    apply SSet.yonedaEquiv.injective
    rfl
  let e := pullback.congrHom (f₁ := p) rfl hpoint
  have hcompare : f ≫ s ≫ ev ≫ k ≫ e.hom =
      cartesianMappingSimplexFiberComparison D p q hq.overBase i := by
    apply pullback.hom_ext
    · rw [Category.assoc f, Category.assoc s, Category.assoc ev, Category.assoc k,
        cartesianMappingSimplexFiberComparison_fst]
      simp only [e, pullback.congrHom_hom, pullback.map, pullback.lift_fst, Category.comp_id]
      change f ≫ s ≫ ev ≫ k ≫ pullback.fst _ _ = _
      rw [flatRowEvaluation_fst, mappingSimplexFlatRow_family, ← Category.assoc,
        mappingSimplexGrid_last D b v rfl]
      exact Category.assoc _ _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hev : categoricalEquivalences ev := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [← trivialKanFibrations_eq_rlp_monomorphisms]
    exact trivialKanFibrations_cartesianSectionsEvaluation_last m.len
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p β) hp)
  apply categoricalEquivalences.of_postcomp f (s ≫ ev ≫ k ≫ e.hom)
    (categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ hev (categoricalEquivalences.of_isIso _)))
  rw [hcompare]
  exact hq.fiberwise i

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexRowsCofan (m : SimplexCategoryᵒᵖ) : Cofan
    (fun b : ULift.{u} (m.unop ⟶ ⦋n⦌) ↦ D.obj (op (mappingSimplexLastVertex b.down))) :=
  Cofan.mk ((cartesianMappingSimplexRows D).obj m) fun b ↦
    { app := fun _ ↦ ↾fun x ↦ ⟨b.down, x⟩
      naturality := by
        intro k k' a
        apply ConcreteCategory.hom_ext
        intro x
        rfl }

set_option backward.isDefEq.respectTransparency false in
private def mappingSimplexRowsCofanIsColimit (m : SimplexCategoryᵒᵖ) :
    IsColimit (mappingSimplexRowsCofan D m) := by
  apply evaluationJointlyReflectsColimits
  intro k
  refine (isColimitMapCoconeCofanMkEquiv ((evaluation SimplexCategoryᵒᵖ (Type u)).obj k) _ _).2 ?_
  refine Classical.choice ((Cofan.nonempty_isColimit_iff_bijective_fromSigma _).2 ⟨?_, ?_⟩)
  · rintro ⟨⟨b⟩, x⟩ ⟨⟨b'⟩, y⟩ h
    change (⟨b, x⟩ : ((cartesianMappingSimplexRows D).obj m).obj k) = ⟨b', y⟩ at h
    cases h
    rfl
  · rintro ⟨b, x⟩
    exact ⟨⟨ULift.up b, x⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
private theorem categoricalEquivalences_cartesianMappingSimplexRowsComparison
    (m : SimplexCategoryᵒᵖ) :
    categoricalEquivalences ((cartesianMappingSimplexRowsComparison D hp hq).app m) := by
  let A : ULift.{u} (m.unop ⟶ ⦋n⦌) → SSet.{u} :=
    fun b ↦ D.obj (op (mappingSimplexLastVertex b.down))
  let B : ULift.{u} (m.unop ⟶ ⦋n⦌) → SSet.{u} :=
    fun b ↦ flatRow hp (stdSimplex.map b.down)
  let α : Discrete.functor A ⟶ Discrete.functor B :=
    Discrete.natTrans fun b ↦ mappingSimplexFlatRow D hp hq b.as.down
  apply categoricalEquivalences_discreteCoconeMap (mappingSimplexRowsCofanIsColimit D m)
    (flatRowCofanIsColimit hp m.unop) α
  · rintro ⟨⟨b⟩⟩
    apply NatTrans.ext
    funext k
    apply ConcreteCategory.hom_ext
    intro x
    let j := SSet.yonedaEquiv.symm x
    let f := mappingSimplexFlatRow D hp hq b
    change SSet.yonedaEquiv (mappingSimplexCoreGrid D hp hq b j) =
      SSet.yonedaEquiv (flatRowGridIntro hp (stdSimplex.map b)
        (SSet.yonedaEquiv.symm (f.app k x)))
    have hf : SSet.yonedaEquiv.symm (f.app k x) = j ≫ f := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      exact congrArg (f.app k) (Equiv.apply_symm_apply _ _).symm
    rw [hf]
    congr 1
    apply relativeDiagramCore_hom_ext
    · simp only [mappingSimplexCoreGrid, flatRowGridIntro, relativeDiagramCoreGridIntro_fst]
      congr 1
      have hφ := congrArg MarkedSSet.Hom.hom
        (flatMapOverEquiv_comp_parameter _ _ j f)
      change (flatRowFamily hp (stdSimplex.map b) (j ≫ f)).1.hom =
        (j ▷ stdSimplex.obj m.unop) ≫ (flatRowFamily hp (stdSimplex.map b) f).1.hom at hφ
      rw [hφ, mappingSimplexFlatRow_family]
    · simp only [mappingSimplexCoreGrid, flatRowGridIntro, relativeDiagramCoreGridIntro_base]
  · intro b
    exact categoricalEquivalences_mappingSimplexFlatRow D hp hq b.as.down

end RowEquivalence

/-- Diagonal evaluation of the strict relative cores is a categorical equivalence
for the original Cartesian fibration. -/
theorem categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation
    {E B : SSet.{u}} {p : E ⟶ B} (hp : IsCartesianFibration p) :
    categoricalEquivalences (relativeDiagramCoreDiagonalEvaluation hp) := by
  apply categoricalEquivalences_relativeDiagramCoreDiagonalEvaluation_of_mappingSimplexRows _ hp
  intro n X p hp
  obtain ⟨D, q, hq⟩ := exists_cartesianMappingSimplexQuasiEquivalence hp
  exact ⟨D, q, hq, categoricalEquivalences_cartesianMappingSimplexRowsComparison D hp hq⟩

end

end HigherToposTheory
