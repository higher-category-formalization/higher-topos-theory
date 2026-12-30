module

public import HigherToposTheory.Chapter2.UndercategoryFiberLimitHomotopy
import HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import HigherToposTheory.Chapter2.SimplicialSetInduction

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
    (n : ℕ) {K : SSet.{u}} (p : K ⟶ C) :
    IsGood q x ((skeletonOfMono (⊥ : K.Subcomplex).ι n).ι ≫ p) := by
  refine simplicialSet_induction_over_skeletonOfMono (fun _ p ↦ IsGood q x p)
    (fun e p h ↦ hasSimplicialHomotopyInverse_of_diagramIso e p q x h)
    (fun {K} hK p ↦ ?_) (fun n ι _ _ t r b sq p hB hL ↦ ?_) n p
  · let : IsIso (simplicialUndercategoryFiberPostcomp p q x) :=
      isIso_simplicialUndercategoryFiberPostcomp_of_isInitial hK p q x
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (fun _ _ _ _ => inferInstance)
  · have hK : IsGood q x (b ≫ p) := goodCoproduct q x
      (fun _ : ι => Δ[n]) (b ≫ p) (fun _ => goodSimplex q x hp n _)
    have hA : IsGood q x (Limits.Sigma.map (fun _ : ι ↦ (boundary.{u} n).ι) ≫ b ≫ p) :=
      goodCoproduct q x (fun _ : ι => (∂Δ[n] : SSet.{u})) _ (fun _ => hB _)
    have hj : t ≫ r ≫ p = Limits.Sigma.map (fun _ : ι ↦ (boundary.{u} n).ι) ≫ b ≫ p := by
      rw [← Category.assoc, sq.w, Category.assoc]
    exact hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_isPushout
      sq.flip rfl rfl rfl hj q x hA hK hL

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
    change Mono (SSet.relativeCellComplexOfMono.r (⊥ : K.Subcomplex).ι n)
    exact Subcomplex.mono_homOfLE _
  · intro n
    exact goodOfSkeletalStageAll q x hp n p

end
end HigherToposTheory
