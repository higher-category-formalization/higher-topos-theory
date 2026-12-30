module

public import HigherToposTheory.Chapter6.PullbackStableSaturationStrictKanTransport
import all HigherToposTheory.Chapter6.PullbackStableSaturationStrictKanTransport
public import HigherToposTheory.Chapter6.PullbackStableSaturationKanDiagonals
import all HigherToposTheory.Chapter6.PullbackStableSaturationKanDiagonals
import all HigherToposTheory.Chapter1.SimplicialMappingPathComparison
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
import all HigherToposTheory.Chapter4.LimitSectionCriterion
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import HigherToposTheory.Chapter6.SquareShapeComparison

/-!
# The coherent Kan model for iterated diagonals

A strict diagonal into the self-pullback of a Kan fibration determines a
triangle of arrows in spaces. Its long face is the minimum square, and
target evaluation is the degeneracy of the original arrow. This realizes
the strict diagonal as the coherent one used by the compact codiagonals.

Comparing the supplied diagonals with the successive interval cotensors
then turns component surjectivity into a lifting property for all
monomorphisms and proves locality for the original compact family.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v w

namespace HigherToposTheory.PullbackStableSaturation.DiagonalTransport

noncomputable section

private def strictKanBoxOrdinary {m n : ℕ}
    (G : Fin (m + 1) × Fin (n + 1) ⥤ KanCat.{u}) :
    (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ nerve KanCat.{u} where
  app _ := ↾fun z ↦ ((stdSimplex.asOrderHom z.1).monotone.functor.prod'
    (stdSimplex.asOrderHom z.2).monotone.functor) ⋙ G
  naturality _ _ f := by
    ext z
    rfl

private def strictKanBox {m n : ℕ}
    (G : Fin (m + 1) × Fin (n + 1) ⥤ KanCat.{u}) :
    (Δ[m] : SSet.{u + 1}) ⊗ Δ[n] ⟶ spaces.{u} :=
  strictKanBoxOrdinary G ≫ ordinaryToSimplicialNerve KanCat.{u}

private def strictKanLineOrdinary {m : ℕ} (G : Fin (m + 1) ⥤ KanCat.{u}) :
    (Δ[m] : SSet.{u + 1}) ⟶ nerve KanCat.{u} where
  app _ := ↾fun z ↦ (stdSimplex.objEquiv z).toOrderHom.monotone.functor ⋙ G
  naturality _ _ _ := rfl

private def strictKanLine {m : ℕ} (G : Fin (m + 1) ⥤ KanCat.{u}) :
    (Δ[m] : SSet.{u + 1}) ⟶ spaces.{u} :=
  strictKanLineOrdinary G ≫ ordinaryToSimplicialNerve KanCat.{u}

private theorem strictKanBox_reindex {m m' n n' : ℕ} (f : ⦋m'⦌ ⟶ ⦋m⦌) (g : ⦋n'⦌ ⟶ ⦋n⦌)
    (G : Fin (m + 1) × Fin (n + 1) ⥤ KanCat.{u}) :
    (stdSimplex.map f ⊗ₘ stdSimplex.map g) ≫ strictKanBox G =
      strictKanBox ((f.toOrderHom.monotone.functor.prod g.toOrderHom.monotone.functor) ⋙ G) := by
  apply NatTrans.ext
  funext k
  ext z
  rfl

private def liftSquarePoset : Fin 2 × Fin 2 ⥤ SquarePoset.{u} where
  obj x := ⟨x⟩
  map h := homOfLE (ULift.up_le.2 ⟨leOfHom h.1, leOfHom h.2⟩)

private theorem uncurry_strictSquare
    {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (l : P ⟶ A) (r : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : l ≫ p = r ≫ q) :
    let row₀ := ComposableArrows.mk₁
      (ObjectProperty.homMk r : KanCat.of P ⟶ KanCat.of B)
    let row₁ := ComposableArrows.mk₁
      (ObjectProperty.homMk p : KanCat.of A ⟶ KanCat.of S)
    let k : row₀ ⟶ row₁ := ComposableArrows.homMk₁
      (ObjectProperty.homMk l) (ObjectProperty.homMk q)
      (by apply ObjectProperty.hom_ext; exact w.symm)
    Functor.uncurry.obj (ComposableArrows.mk₁ k) =
      liftSquarePoset ⋙ strictKanDiagram (strictSquareDiagram l r p q w)
        (strictSquareDiagram_kanComplex l r p q w) := by
  intro row₀ row₁ k
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ h
    have h₁ := leOfHom h.1
    have h₂ := leOfHom h.2
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
    all_goals
      first
      | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h₁).elim
      | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h₂).elim
      | simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
          (show _ = _ by rfl)

private theorem strictKanBox_eq_strictKanSquareNerve
    {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
    (l : P ⟶ A) (r : P ⟶ B) (p : A ⟶ S) (q : B ⟶ S) (w : l ≫ p = r ≫ q) :
    let row₀ := ComposableArrows.mk₁
      (ObjectProperty.homMk r : KanCat.of P ⟶ KanCat.of B)
    let row₁ := ComposableArrows.mk₁
      (ObjectProperty.homMk p : KanCat.of A ⟶ KanCat.of S)
    let k : row₀ ⟶ row₁ := ComposableArrows.homMk₁
      (ObjectProperty.homMk l) (ObjectProperty.homMk q)
      (by apply ObjectProperty.hom_ext; exact w.symm)
    strictKanBox (Functor.uncurry.obj (ComposableArrows.mk₁ k)) =
      strictKanSquareNerve l r p q w := by
  intro row₀ row₁ k
  apply NatTrans.ext
  funext a
  obtain ⟨⟨n⟩⟩ := a
  ext z
  change (strictKanBox (Functor.uncurry.obj (ComposableArrows.mk₁ k))).app (op ⦋n⦌) z =
    (strictKanSquareNerve l r p q w).app (op ⦋n⦌) z
  rw [strictKanSquareNerve_app]
  rcases z with ⟨x, y⟩
  apply congrArg ordinaryChainSimplex
  have he := uncurry_strictSquare l r p q w
  change ((stdSimplex.asOrderHom x).monotone.functor.prod'
      (stdSimplex.asOrderHom y).monotone.functor) ⋙
      Functor.uncurry.obj (ComposableArrows.mk₁ k) = _
  rw [he]
  rfl

private theorem strictKanLine_mk₁ {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] (f : A ⟶ B) :
    strictKanLine (ComposableArrows.mk₁
      (ObjectProperty.homMk f : KanCat.of A ⟶ KanCat.of B)) = strictEdgeKan f := by
  apply SSet.yonedaEquiv.injective
  have he : SSet.yonedaEquiv (strictEdgeKan f) =
      (show spaces.{u} _⦋1⦌ from ordinaryChainSimplex (ComposableArrows.mk₁
        (ObjectProperty.homMk f : KanCat.of A ⟶ KanCat.of B))) :=
    SSet.yonedaEquiv.apply_symm_apply _
  rw [he, strictKanLine, SSet.yonedaEquiv_comp]
  apply congrArg ordinaryChainSimplex
  refine ComposableArrows.ext₁ rfl rfl ?_
  let fk : KanCat.of A ⟶ KanCat.of B := ObjectProperty.homMk f
  change fk = eqToHom (rfl : KanCat.of A = KanCat.of A) ≫ fk ≫
    eqToHom (rfl : KanCat.of B = KanCat.of B)
  simp

private theorem strictKanLine_reindex {m n : ℕ} (a : ⦋m⦌ ⟶ ⦋n⦌)
    (G : Fin (n + 1) ⥤ KanCat.{u}) :
    stdSimplex.map a ≫ strictKanLine G =
      strictKanLine (a.toOrderHom.monotone.functor ⋙ G) := by
  apply NatTrans.ext
  funext d
  ext z
  rfl

private theorem strictKanBox_fixedLeft {m : ℕ} (i : Fin 2) (G : Fin 2 ⥤ Fin (m + 1) ⥤ KanCat.{u}) :
    leftCylinderEndpoint i (Δ[m] : SSet.{u + 1}) ≫ strictKanBox (Functor.uncurry.obj G) =
      strictKanLine (G.obj i) := by
  apply NatTrans.ext
  funext d
  ext z
  apply congrArg ordinaryChainSimplex
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y f
  dsimp [strictKanLineOrdinary, strictKanBoxOrdinary]
  let a := (stdSimplex.asOrderHom z).monotone.functor
  change (G.map (homOfLE (le_rfl : i ≤ i))).app (a.obj x) ≫ (G.obj i).map (a.map f) =
    eqToHom (rfl : (G.obj i).obj (a.obj x) = _) ≫ (G.obj i).map (a.map f) ≫
      eqToHom (rfl : (G.obj i).obj (a.obj y) = _)
  rw [show homOfLE (le_rfl : i ≤ i) = 𝟙 i from Subsingleton.elim _ _]
  simp

private theorem strictKanBox_fixedRight {m : ℕ} (i : Fin 2) (G : Fin (m + 1) ⥤ Fin 2 ⥤ KanCat.{u}) :
    (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ strictKanBox (Functor.uncurry.obj G) =
      strictKanLine (G ⋙ (evaluation (Fin 2) KanCat.{u}).obj i) := by
  fin_cases i
  all_goals
    apply NatTrans.ext
    funext d
    ext z
    apply congrArg ordinaryChainSimplex
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
    intro x y f
    let a := (stdSimplex.asOrderHom z).monotone.functor
    first
    | change (G.map (a.map f)).app 0 ≫ (G.obj (a.obj y)).map (homOfLE (le_rfl : (0 : Fin 2) ≤ 0)) =
        eqToHom (rfl : (G.obj (a.obj x)).obj 0 = _) ≫ (G.map (a.map f)).app 0 ≫
          eqToHom (rfl : (G.obj (a.obj y)).obj 0 = _)
      rw [show homOfLE (le_rfl : (0 : Fin 2) ≤ 0) = 𝟙 0 from Subsingleton.elim _ _]
      simp
    | change (G.map (a.map f)).app 1 ≫ (G.obj (a.obj y)).map (homOfLE (le_rfl : (1 : Fin 2) ≤ 1)) =
        eqToHom (rfl : (G.obj (a.obj x)).obj 1 = _) ≫ (G.map (a.map f)).app 1 ≫
          eqToHom (rfl : (G.obj (a.obj y)).obj 1 = _)
      rw [show homOfLE (le_rfl : (1 : Fin 2) ≤ 1) = 𝟙 1 from Subsingleton.elim _ _]
      simp

private def reindexSecond {m n : ℕ} (f : Fin (m + 1) ⥤ Fin (n + 1)) :
    (Fin (n + 1) ⥤ KanCat.{u}) ⥤ (Fin (m + 1) ⥤ KanCat.{u}) where
  obj G := f ⋙ G
  map h := { app x := h.app (f.obj x), naturality _ _ g := h.naturality (f.map g) }

private theorem uncurry_reindexSecond {m n a : ℕ} (f : Fin (m + 1) ⥤ Fin (n + 1))
    (T : Fin (a + 1) ⥤ Fin (n + 1) ⥤ KanCat.{u}) :
    ((𝟭 (Fin (a + 1))).prod f) ⋙ Functor.uncurry.obj T =
      Functor.uncurry.obj (T ⋙ reindexSecond f) := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro x y h
  change (T.map h.1).app (f.obj x.2) ≫ (T.obj y.1).map (f.map h.2) =
    eqToHom (rfl : (T.obj x.1).obj (f.obj x.2) = _) ≫
      ((T.map h.1).app (f.obj x.2) ≫ (T.obj y.1).map (f.map h.2)) ≫
      eqToHom (rfl : (T.obj y.1).obj (f.obj y.2) = _)
  simp

private theorem mk₁_comp {C D : Type*} [Category C] [Category D]
    {X Y : C} (f : X ⟶ Y) (G : C ⥤ D) :
    ComposableArrows.mk₁ f ⋙ G = ComposableArrows.mk₁ (G.map f) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private theorem strictKanBox_reindexRight {m n a : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (T : Fin (a + 1) ⥤ Fin (n + 1) ⥤ KanCat.{u}) :
    (𝟙 (Δ[a] : SSet.{u + 1}) ⊗ₘ stdSimplex.map f) ≫ strictKanBox (Functor.uncurry.obj T) =
      strictKanBox (Functor.uncurry.obj (T ⋙ reindexSecond f.toOrderHom.monotone.functor)) := by
  have h := strictKanBox_reindex (𝟙 ⦋a⦌) f (Functor.uncurry.obj T)
  rw [CategoryTheory.Functor.map_id] at h
  rw [h]
  congr 1

private def minFunctor : Fin 2 × Fin 2 ⥤ Fin 2 where
  obj a := min a.1 a.2
  map h := homOfLE (min_le_min (leOfHom h.1) (leOfHom h.2))

private theorem strictKanBox_min (G : Fin 2 ⥤ KanCat.{u}) :
    strictKanBox (minFunctor ⋙ G) = minEdge ≫ strictKanLine G := by
  apply NatTrans.ext
  funext d
  ext z
  apply congrArg ordinaryChainSimplex
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) ?_
  intro i j h
  let k (i : Fin ((unop d).len + 1)) := min ((stdSimplex.asOrderHom z.1) i) ((stdSimplex.asOrderHom z.2) i)
  change G.map (homOfLE (x := k i) (y := k j) _) =
    eqToHom (rfl : G.obj (k i) = _) ≫ G.map (homOfLE (x := k i) (y := k j) _) ≫
      eqToHom (rfl : G.obj (k j) = _)
  simp

private theorem uncurry_mk₁_min {A B : KanCat.{u}} (p : A ⟶ B) :
    let row₀ := ComposableArrows.mk₁ (𝟙 A)
    let row₁ := ComposableArrows.mk₁ p
    let h : row₀ ⟶ row₁ := ComposableArrows.homMk₁ (𝟙 A) p (by
      change 𝟙 A ≫ p = 𝟙 A ≫ p
      rfl)
    Functor.uncurry.obj (ComposableArrows.mk₁ h) = minFunctor ⋙ row₁ := by
  intro row₀ row₁ h
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  · rintro ⟨i, j⟩ ⟨i', j'⟩ g
    have h₁ := leOfHom g.1
    have h₂ := leOfHom g.2
    fin_cases i <;> fin_cases i' <;> fin_cases j <;> fin_cases j'
    all_goals
      first
      | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h₁).elim
      | exact ((by decide : ¬ (1 : Fin 2) ≤ 0) h₂).elim
      | dsimp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        change _ ≫ _ = _
        first
        | change 𝟙 A ≫ 𝟙 A = 𝟙 A
          simp
        | change 𝟙 B ≫ 𝟙 B = 𝟙 B
          simp
        | change 𝟙 A ≫ p = p
          simp

private def face01 (i : Fin 3) : Fin 2 ⥤ Fin 3 :=
  (SimplexCategory.δ i).toOrderHom.monotone.functor

private theorem face01_mk₂ {A B C : KanCat.{u}} (p : A ⟶ B) (q : B ⟶ C) :
    face01 0 ⋙ ComposableArrows.mk₂ p q = ComposableArrows.mk₁ q ∧
    face01 1 ⋙ ComposableArrows.mk₂ p q = ComposableArrows.mk₁ (p ≫ q) ∧
    face01 2 ⋙ ComposableArrows.mk₂ p q = ComposableArrows.mk₁ p := by
  refine ⟨?_, ?_, ?_⟩ <;> refine ComposableArrows.ext₁ rfl rfl ?_
  · change q = eqToHom (rfl : B = B) ≫ q ≫ eqToHom (rfl : C = C)
    simp
  · change p ≫ q = eqToHom (rfl : A = A) ≫ (p ≫ q) ≫ eqToHom (rfl : C = C)
    simp
  · change p = eqToHom (rfl : A = A) ≫ p ≫ eqToHom (rfl : B = B)
    simp

private theorem degeneracy01_mk₁ {A B : KanCat.{u}} (p : A ⟶ B) :
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom.monotone.functor ⋙ ComposableArrows.mk₁ p =
      ComposableArrows.mk₂ (𝟙 A) p := by
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change 𝟙 A = eqToHom (rfl : A = A) ≫ 𝟙 A ≫ eqToHom (rfl : A = A)
    simp
  · change p = eqToHom (rfl : A = A) ≫ p ≫ eqToHom (rfl : B = B)
    simp

/-- The strict diagonal into an actual self-pullback of a Kan fibration gives the
coherent diagonal of its original edge of spaces. -/
theorem isDiagonal_strictEdgeKan
    {X Y P : SSet.{u}} [X.KanComplex] [Y.KanComplex] [P.KanComplex]
    (p : X ⟶ Y) [Fibration p] (l r : P ⟶ X) (h : IsPullback l r p p)
    (d : X ⟶ P) (hl : d ≫ l = 𝟙 X) (hr : d ≫ r = 𝟙 X) :
    ∃ F, IsDiagonal (strictEdgeKan p) (strictEdgeKan d) F := by
  let Xk := KanCat.of X
  let Yk := KanCat.of Y
  let Pk := KanCat.of P
  let pk : Xk ⟶ Yk := ObjectProperty.homMk p
  let lk : Pk ⟶ Xk := ObjectProperty.homMk l
  let rk : Pk ⟶ Xk := ObjectProperty.homMk r
  let dk : Xk ⟶ Pk := ObjectProperty.homMk d
  have hlk : dk ≫ lk = 𝟙 Xk := by
    apply ObjectProperty.hom_ext
    exact hl
  have hrk : dk ≫ rk = 𝟙 Xk := by
    apply ObjectProperty.hom_ext
    exact hr
  have hpk : rk ≫ pk = lk ≫ pk := by
    apply ObjectProperty.hom_ext
    exact h.w.symm
  let top := ComposableArrows.mk₂ dk lk
  let bot := ComposableArrows.mk₂ (𝟙 Xk) pk
  let k : top ⟶ bot := ComposableArrows.homMk₂ (𝟙 Xk) rk pk
    (by change dk ≫ rk = 𝟙 Xk ≫ 𝟙 Xk; simpa using hrk)
    (by change lk ≫ pk = rk ≫ pk; exact hpk.symm)
  let T := ComposableArrows.mk₁ k
  let t := curry (strictKanBox (Functor.uncurry.obj T))
  let F := curry (strictKanSquareNerve r l p p h.w.symm)
  have hlim : IsLimitDiagram (arrowCoherentSquare F) := by
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, show F = curry (strictKanSquareNerve r l p p h.w.symm) from rfl,
      uncurry_curry]
    exact isPullbackSquare_strictKanSquareNerve r l p p h.flip
  have hstep₁ : stdSimplex.δ (0 : Fin 3) ≫ t = F := by
    dsimp only [t, F]
    rw [← curry_natural_left, ← id_tensorHom,
      show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) from rfl,
      strictKanBox_reindexRight]
    rw [show (SimplexCategory.δ (0 : Fin 3)).toOrderHom.monotone.functor = face01 0 from rfl, show T = ComposableArrows.mk₁ k from rfl, mk₁_comp]
    congr 1
    let k' : ComposableArrows.mk₁ lk ⟶ ComposableArrows.mk₁ pk :=
      ComposableArrows.homMk₁ rk pk (by change lk ≫ pk = rk ≫ pk; exact hpk.symm)
    have e : ComposableArrows.mk₁ ((reindexSecond (face01 0)).map k) = ComposableArrows.mk₁ k' := by
      refine ComposableArrows.ext₁ (face01_mk₂ dk lk).1 (face01_mk₂ (𝟙 Xk) pk).1 ?_
      apply NatTrans.ext
      funext i
      simp only [NatTrans.comp_app, eqToHom_app]
      fin_cases i
      · change rk = eqToHom (rfl : Pk = Pk) ≫ rk ≫ eqToHom (rfl : Xk = Xk)
        simp
      · change pk = eqToHom (rfl : Xk = Xk) ≫ pk ≫ eqToHom (rfl : Yk = Yk)
        simp
    rw [e]
    exact strictKanBox_eq_strictKanSquareNerve r l p p h.w.symm
  have hend : t ≫ arrowEndpoint spaces.{u} 1 = stdSimplex.σ (0 : Fin 2) ≫ strictEdgeKan p := by
    rw [show t = curry (strictKanBox (Functor.uncurry.obj T)) from rfl, curry_arrowEndpoint,
      strictKanBox_fixedLeft, show T.obj 1 = bot from rfl, ← strictKanLine_mk₁]
    rw [show stdSimplex.σ (0 : Fin 2) = stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) from rfl,
      strictKanLine_reindex, degeneracy01_mk₁]
  have hsrc : stdSimplex.δ (2 : Fin 3) ≫ t ≫ arrowEndpoint spaces.{u} 0 = strictEdgeKan d := by
    rw [show t = curry (strictKanBox (Functor.uncurry.obj T)) from rfl, curry_arrowEndpoint,
      strictKanBox_fixedLeft, show T.obj 0 = top from rfl, ← strictKanLine_mk₁]
    change stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) ≫ strictKanLine top = _
    rw [strictKanLine_reindex, show (SimplexCategory.δ (2 : Fin 3)).toOrderHom.monotone.functor =
      face01 2 from rfl, (face01_mk₂ dk lk).2.2]
  have hbase : F ≫ arrowEndpoint spaces.{u} 1 = strictEdgeKan p := by
    rw [← hstep₁, Category.assoc, hend, ← Category.assoc]
    have e : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        𝟙 (Δ[1] : SSet.{u + 1}) := by
      apply SSet.yonedaEquiv.injective
      rfl
    rw [e, Category.id_comp]
  have htarget : arrowAt F (stdSimplex.obj₀Equiv.symm 1) = strictEdgeKan p := by
    rw [← hstep₁, show t = curry (strictKanBox (Functor.uncurry.obj T)) from rfl,
      ← curry_natural_left, ← id_tensorHom,
      show stdSimplex.δ (0 : Fin 3) = stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) from rfl,
      strictKanBox_reindexRight, arrowAt_curry, strictKanBox_fixedRight, show T = ComposableArrows.mk₁ k from rfl, mk₁_comp, mk₁_comp,
      ← strictKanLine_mk₁]
    rfl
  have hstep₂ : stdSimplex.δ (1 : Fin 3) ≫ t = selfPullbackComparison (strictEdgeKan p) := by
    dsimp only [t, selfPullbackComparison]
    rw [← curry_natural_left, ← id_tensorHom,
      show stdSimplex.δ (1 : Fin 3) = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) from rfl,
      strictKanBox_reindexRight]
    rw [show (SimplexCategory.δ (1 : Fin 3)).toOrderHom.monotone.functor = face01 1 from rfl, show T = ComposableArrows.mk₁ k from rfl, mk₁_comp]
    congr 1
    let k' : ComposableArrows.mk₁ (𝟙 Xk) ⟶ ComposableArrows.mk₁ pk :=
      ComposableArrows.homMk₁ (𝟙 Xk) pk (by change 𝟙 Xk ≫ pk = 𝟙 Xk ≫ pk; rfl)
    have e₀ : face01 1 ⋙ top = ComposableArrows.mk₁ (𝟙 Xk) := by
      rw [show top = ComposableArrows.mk₂ dk lk from rfl, (face01_mk₂ dk lk).2.1, hlk]
    have e₁ : face01 1 ⋙ bot = ComposableArrows.mk₁ pk := by
      rw [show bot = ComposableArrows.mk₂ (𝟙 Xk) pk from rfl, (face01_mk₂ (𝟙 Xk) pk).2.1,
        Category.id_comp]
    have e : ComposableArrows.mk₁ ((reindexSecond (face01 1)).map k) = ComposableArrows.mk₁ k' := by
      refine ComposableArrows.ext₁ e₀ e₁ ?_
      apply NatTrans.ext
      funext i
      simp only [NatTrans.comp_app]
      fin_cases i
      · change 𝟙 Xk = (eqToHom e₀).app 0 ≫ 𝟙 Xk ≫ (eqToHom e₁.symm).app 0
        have a : (eqToHom e₀).app 0 = 𝟙 Xk := eqToHom_app e₀ 0
        have b : (eqToHom e₁.symm).app 0 = 𝟙 Xk := eqToHom_app e₁.symm 0
        rw [a, b]
        exact (Category.id_comp _).symm.trans (congrArg (𝟙 Xk ≫ ·) (Category.id_comp _).symm)
      · change pk = (eqToHom e₀).app 1 ≫ pk ≫ (eqToHom e₁.symm).app 1
        have a : (eqToHom e₀).app 1 = 𝟙 Xk := eqToHom_app e₀ 1
        have b : (eqToHom e₁.symm).app 1 = 𝟙 Yk := eqToHom_app e₁.symm 1
        rw [a, b]
        exact (Category.id_comp pk).symm.trans (congrArg (𝟙 Xk ≫ ·) (Category.comp_id pk).symm)
    rw [e, uncurry_mk₁_min, strictKanBox_min]
    exact congrArg (minEdge ≫ ·) (strictKanLine_mk₁ p)
  exact ⟨F, hlim, htarget, hbase, t, hstep₁, hstep₂, hend, hsrc⟩

open KanDiagonals
open SimplicialMappingPath (constantPath)

private def nextIntervalArrow (p : Arrow SSet.{u}) : Arrow SSet.{u} :=
  Arrow.mk (intervalCotensor p.hom).π

private theorem iteratedIntervalCotensor_succ (p : Arrow SSet.{u}) (n : ℕ) :
    iteratedIntervalCotensor p (n + 1) =
      nextIntervalArrow (iteratedIntervalCotensor p n) := by
  induction n generalizing p with
  | zero =>
    rw [iteratedIntervalCotensor.eq_2, iteratedIntervalCotensor.eq_1, iteratedIntervalCotensor.eq_1]
    rfl
  | succ n ih =>
    rw [iteratedIntervalCotensor.eq_2, show iteratedIntervalCotensor p (n + 1) =
      iteratedIntervalCotensor (nextIntervalArrow p) n from iteratedIntervalCotensor.eq_2 _ _]
    exact ih (nextIntervalArrow p)

private theorem nextIntervalArrow_kan (p : Arrow SSet.{u})
    [p.left.KanComplex] [p.right.KanComplex] [Fibration p.hom] :
    (nextIntervalArrow p).left.KanComplex ∧ (nextIntervalArrow p).right.KanComplex ∧
      Fibration (nextIntervalArrow p).hom := by
  let E := intervalCotensor p.hom
  let : Fibration E.π := fibration_pullbackObjObjπ E
  let : Fibration E.snd := (SSet.modelCategoryQuillen.fibration_iff _).2
    (SSet.modelCategoryQuillen.J.rlp.of_isPullback E.isPullback
      ((SSet.modelCategoryQuillen.fibration_iff ((ihom intervalEndpoints.toSSet).map p.hom)).1 inferInstance))
  let : ((internalHom.obj (op (Δ[1] : SSet.{u}))).obj p.right).KanComplex :=
    inferInstanceAs (((ihom (Δ[1] : SSet.{u})).obj p.right).KanComplex)
  let : E.pt.KanComplex := isFibrant_of_fibration E.snd
  refine ⟨?_, ?_, ?_⟩
  · change ((ihom (Δ[1] : SSet.{u})).obj p.left).KanComplex
    infer_instance
  · change E.pt.KanComplex
    infer_instance
  · change Fibration E.π
    infer_instance

private theorem iteratedIntervalCotensor_kan (p : Arrow SSet.{u}) (n : ℕ)
    [p.left.KanComplex] [p.right.KanComplex] [Fibration p.hom] :
    (iteratedIntervalCotensor p n).left.KanComplex ∧ (iteratedIntervalCotensor p n).right.KanComplex ∧
      Fibration (iteratedIntervalCotensor p n).hom := by
  induction n with
  | zero =>
    rw [iteratedIntervalCotensor.eq_1]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  | succ n ih =>
    obtain ⟨hA, hB, hP⟩ := ih
    rw [iteratedIntervalCotensor_succ]
    exact nextIntervalArrow_kan (iteratedIntervalCotensor p n)

private def intervalPower (p : Arrow SSet.{u}) (n : ℕ) : Arrow SSet.{u} :=
  Nat.rec p (fun _ q ↦ nextIntervalArrow q) n

private theorem intervalPower_eq_iterated (p : Arrow SSet.{u}) (n : ℕ) :
    intervalPower p n = iteratedIntervalCotensor p n := by
  induction n with
  | zero => exact (iteratedIntervalCotensor.eq_1 p).symm
  | succ n ih =>
    change nextIntervalArrow (intervalPower p n) = _
    rw [ih, iteratedIntervalCotensor_succ]

private theorem intervalPower_kan (p : Arrow SSet.{u}) (n : ℕ)
    [p.left.KanComplex] [p.right.KanComplex] [Fibration p.hom] :
    (intervalPower p n).left.KanComplex ∧ (intervalPower p n).right.KanComplex ∧
      Fibration (intervalPower p n).hom :=
  by
    rw [intervalPower_eq_iterated]
    exact iteratedIntervalCotensor_kan p n

private def intervalPowerEdge (p : Arrow SSet.{u}) (n : ℕ)
    [p.left.KanComplex] [p.right.KanComplex] [Fibration p.hom] :
    (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  @strictEdgeKan (intervalPower p n).left (intervalPower p n).right
    (intervalPower_kan p n).1 (intervalPower_kan p n).2.1 (intervalPower p n).hom

private abbrev spacesHomotopyArrow (f : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :=
  Arrow.mk (SSet.HomotopyCategory.homMk (originalTypedEdge f))

private theorem intervalPower_matches_diagonal_chain
    (p : Arrow SSet.{u}) [p.left.KanComplex] [p.right.KanComplex] [Fibration p.hom]
    (f : ℕ → ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
    (h₀ : Nonempty (spacesHomotopyArrow (f 0) ≅ spacesHomotopyArrow (strictEdgeKan p.hom)))
    (h : ∀ n, ∃ F, IsDiagonal (f n) (f (n + 1)) F) :
    ∀ n, Nonempty (spacesHomotopyArrow (f n) ≅ spacesHomotopyArrow (intervalPowerEdge p n)) := by
  intro n
  induction n with
  | zero => exact h₀
  | succ n ih =>
    obtain ⟨e⟩ := ih
    obtain ⟨F, hF⟩ := h n
    let q := intervalPower p n
    let : q.left.KanComplex := (intervalPower_kan p n).1
    let : q.right.KanComplex := (intervalPower_kan p n).2.1
    let : Fibration q.hom := (intervalPower_kan p n).2.2
    obtain ⟨P, l, r, d, j, hP, hq, hl, hr, hj, hd⟩ := exists_strictDiagonalComparison q.hom
    let : P.KanComplex := hP
    obtain ⟨Q, hQ⟩ := isDiagonal_strictEdgeKan q.hom l r hq d hl hr
    obtain ⟨ed⟩ := transportedDiagonals_iso hF hQ e
    let : ((ihom (Δ[1] : SSet.{u})).obj q.left).KanComplex := (nextIntervalArrow_kan q).1
    let : (intervalCotensor q.hom).pt.KanComplex := (nextIntervalArrow_kan q).2.1
    obtain ⟨es⟩ := strictEdgeKan_arrow_iso_of_square (constantPath q.left) j hd.symm
      (constantPath_homotopyInverse q.left) hj
    let es' : transportedArrow (strictEdgeKan d) ≅ transportedArrow (intervalPowerEdge p (n + 1)) :=
      liftedSpacesTransport.mapArrow.mapIso es
    exact transportedArrow_reflects_iso (ed ≪≫ es')

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem strictKanEdge_equivalence {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) (hw : WeakEquivalence p) :
    IsIso (spacesHomotopyArrow (strictEdgeKan p)).hom := by
  let g : KanCat.of X ⟶ KanCat.of Y := ObjectProperty.homMk p
  have hEq : (kanOrdinaryEdge g).edge = (originalTypedEdge (strictEdgeKan p)).edge := by
    change (show spaces.{u} _⦋1⦌ from ordinaryChainSimplex (ComposableArrows.mk₁ g)) =
      SSet.yonedaEquiv (SSet.yonedaEquiv.symm _)
    exact (SSet.yonedaEquiv.apply_symm_apply _).symm
  exact isIso_homMk_of_edge_eq _ _ hEq (kanOrdinaryEdge_isIso g ((weakEquivalence_iff p).1 hw))

/-- A spaces arrow whose supplied iterated diagonals all surject on components
is an equivalence. The component test uses the transported original arrows. -/
theorem isEquivalenceEdge_of_iterated_diagonal_components
    (f : ℕ → ((Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}))
    (h : ∀ n, ∃ F, IsDiagonal (f n) (f (n + 1)) F)
    (hComponents : ∀ n, Function.Surjective (kanComponents.map (transportedArrow (f n)).hom)) :
    IsEquivalenceEdge (f 0) := by
  obtain ⟨A, B, hA, hB, g, hg⟩ := exists_strictEdgeKan (f 0)
  let T := MorphismProperty.factorizationData (trivialCofibrations SSet.{u}) (fibrations SSet.{u}) g
  let : Fibration T.p := (HomotopicalAlgebra.fibration_iff _).2 T.hp
  let : T.Z.KanComplex := isFibrant_of_fibration T.p
  have hI : WeakEquivalence T.i := (mem_trivialCofibrations_iff _).1 T.hi |>.2
  have hI' : HasSimplicialHomotopyInverse T.i := (hasSimplicialHomotopyInverse_iff_geometric _).2
    ((weakEquivalence_iff _).1 hI)
  have hId : HasSimplicialHomotopyInverse (𝟙 B) := (hasSimplicialHomotopyInverse_iff_geometric _).2
    (simplicialGeometricWeakEquivalences.of_isIso _)
  obtain ⟨e₀⟩ := strictEdgeKan_arrow_iso_of_square (g := g) (g' := T.p) T.i (𝟙 B)
    (by rw [Category.comp_id, T.fac]) hI' hId
  let e : spacesHomotopyArrow (f 0) ≅ spacesHomotopyArrow (strictEdgeKan T.p) :=
    eqToIso (congrArg spacesHomotopyArrow hg.symm) ≪≫ e₀
  let q := Arrow.mk T.p
  let : q.left.KanComplex := inferInstanceAs T.Z.KanComplex
  let : q.right.KanComplex := hB
  let : Fibration q.hom := inferInstanceAs (Fibration T.p)
  have h₀ : Nonempty (spacesHomotopyArrow (f 0) ≅ spacesHomotopyArrow (strictEdgeKan q.hom)) := ⟨e⟩
  have hSur (n : ℕ) : Function.Surjective (SSet.mapπ₀ (intervalPower q n).hom) := by
    obtain ⟨e'⟩ := intervalPower_matches_diagonal_chain q f h₀ h n
    let e'' : transportedArrow (f n) ≅ transportedArrow (intervalPowerEdge q n) :=
      liftedSpacesTransport.mapArrow.mapIso e'
    have hc := (surjective_kanComponents_of_arrowIso e'').1 (hComponents n)
    let : (intervalPower q n).left.KanComplex := (intervalPower_kan q n).1
    let : (intervalPower q n).right.KanComplex := (intervalPower_kan q n).2.1
    exact (surjective_transportedArrow_strictEdgeKan_iff (intervalPower q n).hom).1 hc
  have hR := rlp_monomorphisms_of_iterated_interval_components T.p (fun n ↦ by
    rw [← intervalPower_eq_iterated]
    exact hSur n)
  have hC : cofibrations SSet.{u} = MorphismProperty.monomorphisms SSet.{u} := by
    ext X Y k
    exact (cofibration_iff k).symm.trans (SSet.modelCategoryQuillen.cofibration_iff k)
  rw [← hC, cofibrations_rlp] at hR
  let : IsIso (spacesHomotopyArrow (strictEdgeKan T.p)).hom :=
    strictKanEdge_equivalence T.p (mem_trivialFibrations_iff _ |>.1 hR |>.2)
  let : IsIso e.hom.left := Arrow.leftFunc.map_isIso e.hom
  let : IsIso e.hom.right := Arrow.rightFunc.map_isIso e.hom
  have hh : IsIso (spacesHomotopyArrow (f 0)).hom := by
    have w : (spacesHomotopyArrow (f 0)).hom = e.hom.left ≫
        (spacesHomotopyArrow (strictEdgeKan T.p)).hom ≫ inv e.hom.right := by
      rw [← Category.assoc, e.hom.w, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [w]
    infer_instance
  change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (f 0))))
  exact isIso_homMk_of_edge_eq (originalTypedEdge (f 0)) _ rfl hh

/-- Surjectivity on represented components for the actual compact family
implies locality for that family, using its literal iterated codiagonals. -/
theorem isLocal_compactGenerators_of_surjective_components
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} (z : C _⦋0⦌)
    (hColim : ∀ p : (Λ[2, 0] : SSet.{u}) ⟶ C, ∃ c, IsInfinityColimit p c)
    (hCompact : ∀ (f : (Δ[1] : SSet.{u}) ⟶ C) (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj C),
      HasCompactEndpoints.{u,v,w} κ f → IsColimitDiagram (arrowCoherentPushoutSquare F) →
      arrowAt F (stdSimplex.obj₀Equiv.symm 0) = f → F ≫ arrowEndpoint C 0 = f →
      IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) 1))
    (hComponents : ∀ f, CompactGenerators.{u,v,w} κ S f →
      Function.Surjective (kanComponents.map (transportedArrow (LocalEquivalences.representedEdge z f)).hom)) :
    LocalEquivalences.IsLocal {f | CompactGenerators.{u,v,w} κ S f} z := by
  intro f hf
  obtain ⟨a, F, h₀, h⟩ := exists_iterated_compactCodiagonal hColim hCompact hf
  have he : IsEquivalenceEdge (LocalEquivalences.representedEdge z (a 0)) :=
    isEquivalenceEdge_of_iterated_diagonal_components (fun n ↦ LocalEquivalences.representedEdge z (a n))
      (fun n ↦ ⟨representedCodiagonalSquare z (F n), (h n).2.2 z⟩)
      (fun n ↦ hComponents (a n) (h n).1)
  exact h₀ ▸ he

end

end HigherToposTheory.PullbackStableSaturation.DiagonalTransport
