module

public import HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
public import HigherToposTheory.Chapter7.RelativeDiagramCoreBaseChange
public import HigherToposTheory.Chapter3.BisimplicialJoyalDiagonal
import HigherToposTheory.Chapter2.ProductSimplexTests
import all HigherToposTheory.Chapter7.RelativeDiagramDiagonalEvaluation
import all HigherToposTheory.Chapter1.BisimplicialDiagonalHomotopyColimit
import all HigherToposTheory.Chapter3.CartesianMappingSimplexBaseChange
import all HigherToposTheory.Chapter3.LeftFibrationCotensor
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose

/-! A printed Cartesian mapping simplex gives a coherent comparison from its
last-vertex diagram values into the actual Cartesian relative cores over a standard
base simplex. Diagonal evaluation recovers the original comparison map. -/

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

end

end HigherToposTheory
