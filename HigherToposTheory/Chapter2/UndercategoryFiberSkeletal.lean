module

public import HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy
import HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Strict-fiber homotopy equivalence from point diagrams

HTT Lemma 2.4.5.1 (April 9, 2017, printed pp. 134–135, PDF pp. 152–153)
reduces each actual strict undercategory-fiber comparison to the point case.
The Mathlib skeletal presentation attaches the coproduct of all cells of a
fixed dimension together. The analogous comparison for each boundary follows
by dimension induction. The countable colimit of these stages is the original
shape, with no finite-dimensional hypothesis. This proves the reduction
given the point comparisons. The source full-faithfulness implication for
points requires the coherent enriched mapping model.
-/

public section

open CategoryTheory Opposite Limits SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
noncomputable section

private theorem hasSimplicialHomotopyInverse_of_diagramIso
    {A B C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (e : A ≅ B) (p : B ⟶ C) (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (h : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp (e.hom ≫ p) q x)) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x) := by
  let E : Over.mk (e.hom ≫ p) ≅ Over.mk p := Over.isoMk e rfl
  let F : (Over C)ᵒᵖ ⥤ SSet.{u} := simplicialUndercategoryStrictFiberFunctor x
  let E' : Over.mk ((e.hom ≫ p) ≫ q) ≅ Over.mk (p ≫ q) :=
    Over.isoMk e (Category.assoc e.hom p q).symm
  let G := simplicialUndercategoryStrictFiberFunctor (x ≫ q)
  let a := simplicialUndercategoryFiberRestrictTo p e.hom rfl x
  let b := simplicialUndercategoryFiberRestrictTo (p ≫ q) e.hom
    (Category.assoc e.hom p q).symm (x ≫ q)
  let f := simplicialUndercategoryFiberPostcomp (e.hom ≫ p) q x
  let g := simplicialUndercategoryFiberPostcomp p q x
  let : IsIso a := show IsIso (F.map E.hom.op) from inferInstance
  let : IsIso b := show IsIso (G.map E'.hom.op) from inferInstance
  have w : a ≫ f = g ≫ b :=
    simplicialUndercategoryFiberRestrictTo_postcomp p e.hom rfl q x
  have w' : f ≫ inv b = inv a ≫ g := by
    calc
      f ≫ inv b = inv a ≫ (a ≫ f) ≫ inv b := by simp
      _ = inv a ≫ (g ≫ b) ≫ inv b := by rw [w]
      _ = inv a ≫ g := by simp
  let : (simplicialUndercategoryFiber p x).KanComplex := kanComplex_simplicialUndercategoryFiber p x
  let : (simplicialUndercategoryFiber (p ≫ q) (x ≫ q)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (p ≫ q) (x ≫ q)
  let : (simplicialUndercategoryFiber (e.hom ≫ p) x).KanComplex :=
    kanComplex_simplicialUndercategoryFiber (e.hom ≫ p) x
  let : (simplicialUndercategoryFiber ((e.hom ≫ p) ≫ q) (x ≫ q)).KanComplex :=
    kanComplex_simplicialUndercategoryFiber ((e.hom ≫ p) ≫ q) (x ≫ q)
  exact hasSimplicialHomotopyInverse_of_iso_square f g (inv a) (inv b) w' h

private theorem skeletonOfMono_eq_top_if_dim
    {A B : SSet.{u}} (i : A ⟶ B) (n : ℕ) [B.HasDimensionLT n] :
    SSet.skeletonOfMono i n = ⊤ := by
  apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
  intro d hd a _
  rw [SSet.skeletonOfMono_obj_eq_top i hd]
  exact Set.mem_univ _


open SSet.relativeCellComplexOfMono

private abbrev emptyInclusion (K : SSet.{u}) : ((⊥ : K.Subcomplex) : SSet.{u}) ⟶ K :=
  (⊥ : K.Subcomplex).ι

private abbrev sk (K : SSet.{u}) (n : ℕ) := skeletonOfMono (emptyInclusion K) n

private abbrev IsGood {C D K : SSet.{u}} (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) (p : K ⟶ C) :=
  HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x)

private theorem goodCoproduct
    {J : Type u} {C D : SSet.{u}} (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (F : J → SSet.{u}) (p : (∐ F) ⟶ C)
    (hs : ∀ j, IsGood q x (Sigma.ι F j ≫ p)) : IsGood q x p := by
  let cc := colimit.cocone (Discrete.functor F)
  let d := Over.liftCocone cc p
  let hd := Over.isColimitLiftCocone cc p (colimit.isColimit (Discrete.functor F))
  exact hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_discreteColimit
    q x (c := d) hd (fun j => hs j.as)

private theorem goodSimplex {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hp : ∀ y : (Δ[0] : SSet.{u}) ⟶ C, IsGood q x y)
    (n : ℕ) (p : (Δ[n] : SSet.{u}) ⟶ C) :
    IsGood q x p := by
  apply (hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_iff_finalVertex p q x).2
  exact hp _

/-- At each stage, attach all simplices of that dimension in a single pushout. -/
private theorem goodOfSkeletalStageAll
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hp : ∀ y : (Δ[0] : SSet.{u}) ⟶ C, IsGood q x y)
    (n : ℕ) : ∀ {K : SSet.{u}} (p : K ⟶ C), IsGood q x ((sk K n).ι ≫ p) := by
  induction n with
  | zero =>
      intro K p
      have hz : sk K 0 = ⊥ :=
        (skeletonOfMono_zero (emptyInclusion K)).trans (Subfunctor.range_ι _)
      let I := SSet.Subcomplex.isInitialBot (X := K)
      let I' : IsInitial ((sk K 0) : SSet.{u}) := I.ofIso (Subcomplex.eqToIso hz.symm)
      let : IsIso (simplicialUndercategoryFiberPostcomp ((sk K 0).ι ≫ p) q x) :=
        isIso_simplicialUndercategoryFiberPostcomp_of_isInitial I' ((sk K 0).ι ≫ p) q x
      exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (fun _ _ _ _ => inferInstance)
  | succ n ih =>
      intro K p
      let i := emptyInclusion K
      let inc : (sk K (n + 1) : SSet.{u}) ⟶ K := (sk K (n + 1)).ι
      let p' := inc ≫ p
      let pK := b i n ≫ p'
      let pL := r i n ≫ p'
      let pA := l i n ≫ pK
      let square := (relativeCellComplexOfMono.isPushout i n).flip
      have hj : t i n ≫ pL = pA := by
        dsimp only [pL, pA, pK]
        simp only [← Category.assoc]
        exact congrArg (· ≫ p') (relativeCellComplexOfMono.w i n)
      have hL : IsGood q x pL := by
        have h : r i n ≫ inc = (sk K n).ι := Subcomplex.homOfLE_ι _
        rw [show pL = (r i n ≫ inc) ≫ p from (Category.assoc _ _ _).symm, h]
        exact ih p
      have hK : IsGood q x pK := goodCoproduct q x
        (fun _ : Cell i n => Δ[n]) pK (fun _ => goodSimplex q x hp n _)
      have hA : IsGood q x pA := by
        apply goodCoproduct q x (fun _ : Cell i n => (∂Δ[n] : SSet.{u})) pA
        intro j
        let B : SSet.{u} := ∂Δ[n]
        let pB : B ⟶ C := Sigma.ι (fun _ : Cell i n => B) j ≫ pA
        let iB := emptyInclusion B
        have hb : sk B n = ⊤ := skeletonOfMono_eq_top_if_dim iB n
        let e : (sk B n : SSet.{u}) ≅ B := Subcomplex.eqToIso hb ≪≫ Subcomplex.topIso B
        have he : e.hom = (sk B n).ι := Subcomplex.homOfLE_ι hb.le
        apply hasSimplicialHomotopyInverse_of_diagramIso e pB q x
        rw [he]
        exact ih pB
      let : Mono (l i n) := inferInstanceAs (Mono (Limits.Sigma.map _))
      exact hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_isPushout
        square (p := p') (pK := pK) (pL := pL) (pA := pA) rfl rfl rfl hj q x hA hK hL

/-- Homotopy equivalence of the actual strict-fiber comparison on every point
diagram implies homotopy equivalence on every simplicial diagram shape. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_points
    {C D K : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    (hp : ∀ y : (Δ[0] : SSet.{u}) ⟶ C,
      HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp y q x))
    (p : K ⟶ C) : HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp p q x) := by
  let R := SSet.relativeCellComplex K
  let c : Cocone R.F := ⟨K, R.incl⟩
  let d := Over.liftCocone c p
  let hd := Over.isColimitLiftCocone c p R.isColimit
  apply hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_natColimit
    q x (c := d) hd
  · intro n
    change Mono (r (emptyInclusion K) n)
    exact Subcomplex.mono_homOfLE _
  · intro n
    exact goodOfSkeletalStageAll q x hp n p

end
end HigherToposTheory
