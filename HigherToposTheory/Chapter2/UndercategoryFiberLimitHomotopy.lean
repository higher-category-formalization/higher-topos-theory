module

public import HigherToposTheory.Chapter2.UndercategoryFiberLimits
import HigherToposTheory.Chapter2.UndercategoryFiberPushoutHomotopy
import LeanFormalizations.Quasicategories.KanTowerHomotopyEquivalence
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Over

/-!
# Homotopy equivalences of strict fibers over sequential colimits and coproducts

The limit step of HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135,
PDF p. 153) compares inverse limits of actual strict undercategory fibers.
For sequential diagram colimits with monic transitions, we apply the shared
Kan tower theorem. For a coproduct, the limit property assembles the inverses
and homotopies on all the factors. Both conclusions concern the actual Book
ambient change at a fixed vertex.
-/

public section

open CategoryTheory Opposite Limits SSet HomotopicalAlgebra MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u w v

namespace HigherToposTheory
noncomputable section

set_option maxHeartbeats 1200000 in
private def isLimit_simplicialUndercategoryStrictFiberFunctor_of_natColimit
    {C : SSet.{u}} (x : (Δ[0] : SSet.{u}) ⟶ C)
    {F : ℕ ⥤ Over C} {c : Cocone F} (hc : IsColimit c) :
    IsLimit ((simplicialUndercategoryStrictFiberFunctor x).mapCone c.op) := by
  let e : AsSmall.{u} ℕ ≌ ℕ := AsSmall.equiv.symm
  refine IsLimit.ofWhiskerEquivalence e.op ?_
  let d := c.whisker e.functor
  let hd : IsColimit d := hc.whiskerEquivalence e
  have hD := isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit x hd
  exact hD


private abbrev sourceFiberDiagram {J : Type w} [Category.{v} J] {C : SSet.{u}}
    (x : (Δ[0] : SSet.{u}) ⟶ C) (F : J ⥤ Over C) :=
  F.op ⋙ simplicialUndercategoryStrictFiberFunctor x

private abbrev targetFiberDiagram {J : Type w} [Category.{v} J] {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) (F : J ⥤ Over C) :=
  sourceFiberDiagram (x ≫ q) (F ⋙ Over.map q)

private def fiberDiagramCompare {J : Type w} [Category.{v} J] {C D : SSet.{u}}
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) (F : J ⥤ Over C) :
    sourceFiberDiagram x F ⟶ targetFiberDiagram q x F :=
  Functor.whiskerLeft F.op (simplicialUndercategoryStrictFiberFunctorPostcomp q x)

private theorem hasSimplicialHomotopyInverse_of_coneCompare
    {J : Type w} [Category.{v} J] {F G : J ⥤ SSet.{u}}
    [HasLimit F] [HasLimit G] {c : Cone F} {d : Cone G}
    [c.pt.KanComplex] [d.pt.KanComplex] (hc : IsLimit c) (hd : IsLimit d)
    (g : F ⟶ G) (f : c.pt ⟶ d.pt)
    (hcomp : ∀ j, f ≫ d.π.app j = c.π.app j ≫ g.app j)
    (h : HasSimplicialHomotopyInverse (limMap g)) :
    HasSimplicialHomotopyInverse f := by
  let a := (limit.isLimit F).conePointUniqueUpToIso hc
  let b := (limit.isLimit G).conePointUniqueUpToIso hd
  have ha (j : J) : a.hom ≫ c.π.app j = limit.π F j :=
    (limit.isLimit F).conePointUniqueUpToIso_hom_comp hc j
  have hb (j : J) : b.hom ≫ d.π.app j = limit.π G j :=
    (limit.isLimit G).conePointUniqueUpToIso_hom_comp hd j
  have w : limMap g ≫ b.hom = a.hom ≫ f := by
    apply hd.hom_ext
    intro j
    rw [Category.assoc, hb, limMap_π, Category.assoc, hcomp, ← Category.assoc, ha]
  let : Fibration a.hom := inferInstance
  let : Fibration b.hom := inferInstance
  let : (limit F).KanComplex := isFibrant_of_fibration a.hom
  let : (limit G).KanComplex := isFibrant_of_fibration b.hom
  exact hasSimplicialHomotopyInverse_of_iso_square (limMap g) f a.hom b.hom w h


private theorem fibration_strictFiberFunctor_map {C : SSet.{u}} [C.Quasicategory]
    {A B : Over C} (f : A ⟶ B) [Mono f.left] (x : (Δ[0] : SSet.{u}) ⟶ C) :
    Fibration ((simplicialUndercategoryStrictFiberFunctor x).map f.op) := by
  exact fibration_simplicialUndercategoryFiberRestrictTo B.hom f.left (Over.w f) x


private theorem strictFiberDiagram_kan {C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (F : ℕ ⥤ Over C) (n : ℕ) :
    ((sourceFiberDiagram x F).obj (op n)).KanComplex :=
  kanComplex_simplicialUndercategoryFiber (F.obj n).hom x

private theorem strictFiberDiagram_fibration {C : SSet.{u}} [C.Quasicategory]
    (x : (Δ[0] : SSet.{u}) ⟶ C) (F : ℕ ⥤ Over C) (n : ℕ)
    (hn : Mono (F.map (homOfLE (Nat.le_add_right n 1))).left) :
    Fibration ((sourceFiberDiagram x F).map (homOfLE (Nat.le_add_right n 1)).op) := by
  let _ : Mono (F.map (homOfLE (Nat.le_add_right n 1))).left := hn
  exact fibration_strictFiberFunctor_map (F.map (homOfLE (Nat.le_add_right n 1))) x

private theorem strictFiberDiagram_limitHomotopy {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C) (F : ℕ ⥤ Over C)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_add_right n 1))).left)
    (h : ∀ n : ℕ, HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp (F.obj n).hom q x)) :
    HasSimplicialHomotopyInverse (limMap (fiberDiagramCompare q x F)) := by
  let T : ℕ ⥤ Over D := F ⋙ Over.map q
  have hmonot (n : ℕ) : Mono (T.map (homOfLE (Nat.le_add_right n 1))).left := hmono n
  have hcompare (n : ℕ) : HasSimplicialHomotopyInverse ((fiberDiagramCompare q x F).app (op n)) := h n
  exact hasSimplicialHomotopyInverse_limMap_of_kanTowers (fiberDiagramCompare q x F)
    (strictFiberDiagram_kan x F) (strictFiberDiagram_kan (x ≫ q) T)
    (fun n => strictFiberDiagram_fibration x F n (hmono n))
    (fun n => strictFiberDiagram_fibration (x ≫ q) T n (hmonot n)) hcompare

/-- The actual strict-fiber comparison on a colimit of inclusions is a homotopy
equivalence if every stage comparison is a homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_natColimit
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    {F : ℕ ⥤ Over C} {c : Cocone F} (hc : IsColimit c)
    (hmono : ∀ n : ℕ, Mono (F.map (homOfLE (Nat.le_add_right n 1))).left)
    (h : ∀ n : ℕ, HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp (F.obj n).hom q x)) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp c.pt.hom q x) := by
  let cs : Cone (sourceFiberDiagram x F) :=
    (simplicialUndercategoryStrictFiberFunctor x).mapCone c.op
  let ct : Cone (targetFiberDiagram q x F) :=
    (simplicialUndercategoryStrictFiberFunctor (x ≫ q)).mapCone ((Over.map q).mapCocone c).op
  let g : sourceFiberDiagram x F ⟶ targetFiberDiagram q x F := fiberDiagramCompare q x F
  let hc' : IsColimit ((Over.map q).mapCocone c) := isColimitOfPreserves (Over.map q) hc
  let sc : IsLimit cs := isLimit_simplicialUndercategoryStrictFiberFunctor_of_natColimit x hc
  let tc : IsLimit ct := isLimit_simplicialUndercategoryStrictFiberFunctor_of_natColimit (x ≫ q) hc'
  let : cs.pt.KanComplex := kanComplex_simplicialUndercategoryFiber c.pt.hom x
  let : ct.pt.KanComplex := kanComplex_simplicialUndercategoryFiber (c.pt.hom ≫ q) (x ≫ q)
  let f : cs.pt ⟶ ct.pt := simplicialUndercategoryFiberPostcomp c.pt.hom q x
  have hf (j : ℕᵒᵖ) : f ≫ ct.π.app j = cs.π.app j ≫ g.app j :=
    ((simplicialUndercategoryStrictFiberFunctorPostcomp q x).naturality (c.ι.app j.unop).op).symm
  exact hasSimplicialHomotopyInverse_of_coneCompare sc tc g f hf
    (strictFiberDiagram_limitHomotopy q x F hmono h)


private def coneOfDiscreteOpFamily
    {J : Type v} (F : (Discrete J)ᵒᵖ ⥤ SSet.{u}) (W : SSet.{u})
    (p : ∀ j : (Discrete J)ᵒᵖ, W ⟶ F.obj j) : Cone F where
  pt := W
  π := {
    app := p
    naturality := by
      intro i j f
      obtain rfl : i = j := Opposite.unop_injective (Discrete.ext (Discrete.eq_of_hom f.unop).symm)
      obtain rfl : f = 𝟙 i := Subsingleton.elim _ _
      rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp] }

private def discreteLimitHomotopy {J : Type v} {F : (Discrete J)ᵒᵖ ⥤ SSet.{u}}
    {c : Cone F} (hc : IsLimit c) {A : SSet.{u}} {f g : A ⟶ c.pt}
    (H : ∀ j, SSet.Homotopy (f ≫ c.π.app j) (g ≫ c.π.app j)) : SSet.Homotopy f g := by
  let e := coneOfDiscreteOpFamily F (A ⊗ Δ[1]) (fun j => (H j).h)
  have he (j : (Discrete J)ᵒᵖ) : hc.lift e ≫ c.π.app j = (H j).h := hc.fac e j
  refine simplicialHomotopyOfCylinder (hc.lift e) ?_ ?_
  · apply hc.hom_ext
    intro j
    exact (Category.assoc _ _ _).trans ((congrArg (SSet.ι₀ ≫ ·) (he j)).trans (H j).h₀)
  · apply hc.hom_ext
    intro j
    exact (Category.assoc _ _ _).trans ((congrArg (SSet.ι₁ ≫ ·) (he j)).trans (H j).h₁)

private def precompCylinder {X Y Z : SSet.{u}} (a : X ⟶ Y) {f g : Y ⟶ Z}
    (H : SSet.Homotopy f g) : SSet.Homotopy (a ≫ f) (a ≫ g) :=
  simplicialHomotopyOfCylinder ((a ▷ Δ[1]) ≫ H.h)
    (by rw [SSet.ι₀_comp_assoc, H.h₀]) (by rw [SSet.ι₁_comp_assoc, H.h₁])

private theorem hasSimplicialHomotopyInverse_of_discreteLimitComparison
    {J : Type v} {F G : (Discrete J)ᵒᵖ ⥤ SSet.{u}} {c : Cone F} {d : Cone G}
    (hc : IsLimit c) (hd : IsLimit d) (g : F ⟶ G) (f : c.pt ⟶ d.pt)
    (hf : ∀ j, f ≫ d.π.app j = c.π.app j ≫ g.app j)
    (h : ∀ j, HasSimplicialHomotopyInverse (g.app j)) :
    HasSimplicialHomotopyInverse f := by
  choose inv hL hR using h
  let e := coneOfDiscreteOpFamily F d.pt (fun j => d.π.app j ≫ inv j)
  let k : d.pt ⟶ c.pt := hc.lift e
  have hk (j : (Discrete J)ᵒᵖ) : k ≫ c.π.app j = d.π.app j ≫ inv j := hc.fac e j
  refine ⟨k, ⟨discreteLimitHomotopy hc (fun j => ?_)⟩, ⟨discreteLimitHomotopy hd (fun j => ?_)⟩⟩
  · rw [Category.assoc, hk, ← Category.assoc, hf, Category.assoc,
      Category.id_comp, ← Category.comp_id (c.π.app j)]
    exact precompCylinder (c.π.app j) (hL j).some
  · rw [Category.assoc, hf, ← Category.assoc, hk, Category.assoc,
      Category.id_comp, ← Category.comp_id (d.π.app j)]
    exact precompCylinder (d.π.app j) (hR j).some

/-- Homotopy equivalences of the actual strict fibers on every summand give the
actual homotopy equivalence for the coproduct. -/
theorem hasSimplicialHomotopyInverse_simplicialUndercategoryFiberPostcomp_of_discreteColimit
    {J : Type u} {C D : SSet.{u}} (q : C ⟶ D) (x : (Δ[0] : SSet.{u}) ⟶ C)
    {F : Discrete J ⥤ Over C} {c : Cocone F} (hc : IsColimit c)
    (h : ∀ j, HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp (F.obj j).hom q x)) :
    HasSimplicialHomotopyInverse (simplicialUndercategoryFiberPostcomp c.pt.hom q x) := by
  let cs : Cone (sourceFiberDiagram x F) := (simplicialUndercategoryStrictFiberFunctor x).mapCone c.op
  let ct : Cone (targetFiberDiagram q x F) :=
    (simplicialUndercategoryStrictFiberFunctor (x ≫ q)).mapCone ((Over.map q).mapCocone c).op
  let sc : IsLimit cs := isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit x hc
  let hc' : IsColimit ((Over.map q).mapCocone c) := isColimitOfPreserves (Over.map q) hc
  let tc : IsLimit ct := isLimit_simplicialUndercategoryStrictFiberFunctor_of_isColimit (x ≫ q) hc'
  let g : sourceFiberDiagram x F ⟶ targetFiberDiagram q x F := fiberDiagramCompare q x F
  let f : cs.pt ⟶ ct.pt := simplicialUndercategoryFiberPostcomp c.pt.hom q x
  have hf (j : (Discrete J)ᵒᵖ) : f ≫ ct.π.app j = cs.π.app j ≫ g.app j :=
    simplicialUndercategoryStrictFiberFunctorPostcomp_cocone_leg q x c j.unop
  exact hasSimplicialHomotopyInverse_of_discreteLimitComparison sc tc g f hf (fun j => h j.unop)

end

end HigherToposTheory
