module

public import HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import all HigherToposTheory.Chapter3.MarkedDiagramExteriorProduct
import HigherToposTheory.Chapter3.MarkedAnodyne
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import HigherToposTheory.Chapter3.MarkedStraighteningAnodyne
import HigherToposTheory.Chapter3.MarkedStraighteningCofibrations
import HigherToposTheory.Chapter4.Necklaces
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products

/-!
# Cellular reduction for marked straightening products

This file supplies the cellular reduction of **HTT Proposition 3.2.1.13**
(April 9, 2017, printed pp. 176–177,
[PDF pp. 194–195](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=194)):

* The spine of `Δ[n]`, taken as the necklace subcomplex `necklaceSubcomplex (List.replicate n 1)`,
  whose inclusion is inner anodyne by `innerAnodyneExtensions_necklaceSubcomplex_ι`
  (`Chapter4/Necklaces`). This file only adds the dimension bound
  `hasDimensionLT_necklaceSubcomplex_two`.
* General cellular induction in `MarkedSSetOver S`
  (`MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge`), reducing a natural
  transformation between colimit-preserving, cofibration-preserving, and
  marked-anodyne-preserving functors `MarkedSSetOver S ⥤ MarkedSSet` to the point
  `Δ[0]♭` and the unmarked and marked edges `Δ[1]♭`, `Δ[1]♯`.
* Two-variable reduction of `coherentMarkedStraighteningProductComparison` to pairs of
  points and edges
  (`coherentMarkedStraighteningProductComparison_cartesianEquivalence_of_point_and_edge`).
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
  Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The spine as a necklace

The spine `Δ^{0,1} ∪ Δ^{1,2} ∪ ⋯ ∪ Δ^{n-1,n} ⊆ Δ[n]` is the necklace subcomplex of the list
`List.replicate n 1` (`necklaceSubcomplex`), whose inclusion is inner anodyne by
`innerAnodyneExtensions_necklaceSubcomplex_ι`. Only the dimension bound is added here. -/

/-- A necklace all of whose beads have dimension at most `1` is at most 1-dimensional. -/
theorem hasDimensionLT_necklaceSubcomplex_two (L : List ℕ) (hL : ∀ n ∈ L, n ≤ 1) :
    (necklaceSubcomplex.{u} L : SSet.{u}).HasDimensionLT 2 := by
  induction L with
  | nil =>
    rw [necklaceSubcomplex_nil, hasDimensionLT_subcomplex_top_iff]
    exact (SSet.hasDimensionLT_of_le (Δ[0] : SSet.{u}) 1 2 :)
  | cons n L ih =>
    have hn : n ≤ 1 := hL n List.mem_cons_self
    have := ih fun m hm ↦ hL m (List.mem_cons_of_mem _ hm)
    have hΔ : (Δ[n] : SSet.{u}).HasDimensionLT 2 := SSet.hasDimensionLT_of_le _ (n + 1) 2
    have key : ((segmentFace 0 n (n + L.sum) ⊔
        (necklaceSubcomplex L).image (stdSimplex.map (SimplexCategory.subinterval n L.sum le_rfl)) :
          (Δ[n + L.sum] : SSet.{u}).Subcomplex) : SSet.{u}).HasDimensionLT 2 := by
      rw [sup_eq_iSup, hasDimensionLT_iSup_iff]
      rintro (_ | _)
      · change ((necklaceSubcomplex L).image _ : SSet.{u}).HasDimensionLT 2
        rw [Subcomplex.image_eq_range]
        infer_instance
      · exact (hasDimensionLT_iff_of_iso (segmentFaceIso.{u} 0 n (n + L.sum) (by omega)) 2).1 hΔ
    exact key

/-! ### Cellular induction in `MarkedSSetOver S` -/

namespace MarkedSSet

variable {S : SSet.{u}}

private def isColimit_markedOver_of_forget {J : Type*} [Category J]
    {D : J ⥤ MarkedSSetOver S} {c : Cocone D}
    (hc : IsColimit ((Over.forget (sharp.obj S)).mapCocone c)) : IsColimit c where
  desc s := Over.homMk (hc.desc ((Over.forget (sharp.obj S)).mapCocone s)) (by
    apply hc.hom_ext
    intro j
    rw [← Category.assoc, hc.fac]
    exact (Over.w (s.ι.app j)).trans (Over.w (c.ι.app j)).symm)
  fac s j := Over.OverMorphism.ext (hc.fac ((Over.forget (sharp.obj S)).mapCocone s) j)
  uniq s m hm := Over.OverMorphism.ext
    (hc.uniq ((Over.forget (sharp.obj S)).mapCocone s) m.left fun j ↦
      congrArg Over.Hom.left (hm j))

private theorem isPushout_markedOver_of_forget
    {A B C D : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (w : f ≫ i = g ≫ j) (h : IsPushout f.left g.left i.left j.left) :
    IsPushout f g i j :=
  IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w
    (fun s ↦ Over.homMk (h.desc s.inl.left s.inr.left (congrArg Over.Hom.left s.condition)) (by
      apply h.hom_ext
      · rw [← Category.assoc, h.inl_desc, Over.w s.inl, Over.w i]
      · rw [← Category.assoc, h.inr_desc, Over.w s.inr, Over.w j]))
    (fun s ↦ Over.OverMorphism.ext (h.inl_desc _ _ _))
    (fun s ↦ Over.OverMorphism.ext (h.inr_desc _ _ _))
    (fun s m hm₁ hm₂ ↦ Over.OverMorphism.ext (h.hom_ext
      ((congrArg Over.Hom.left hm₁).trans (h.inl_desc _ _ _).symm)
      ((congrArg Over.Hom.left hm₂).trans (h.inr_desc _ _ _).symm))))

private def flatOverCellDiag {X : SSet.{u}} (p : X ⟶ S) : ULift.{u} ℕ ⥤ MarkedSSetOver S where
  obj n := MarkedSSetOver.mk (flat.obj ((SSet.relativeCellComplex X).F.obj n.down))
    ((SSet.relativeCellComplex X).incl.app n.down ≫ p)
  map {m n} f := Over.homMk (flat.map ((SSet.relativeCellComplex X).F.map (homOfLE f.down.down))) (by
    apply MarkedSSet.hom_ext
    have hnat := (SSet.relativeCellComplex X).incl.naturality (homOfLE f.down.down)
    change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down) ≫
      (SSet.relativeCellComplex X).incl.app n.down ≫ p =
      (SSet.relativeCellComplex X).incl.app m.down ≫ p
    rw [← Category.assoc]
    exact congrArg (· ≫ p) (hnat.trans (Category.comp_id _)))
  map_id n := Over.OverMorphism.ext (MarkedSSet.hom_ext (by
    change (SSet.relativeCellComplex X).F.map (𝟙 n.down) = 𝟙 _
    exact (SSet.relativeCellComplex X).F.map_id n.down))
  map_comp f g := Over.OverMorphism.ext (MarkedSSet.hom_ext (by
    change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down ≫ homOfLE g.down.down) = _
    exact (SSet.relativeCellComplex X).F.map_comp _ _))

private def flatOverCellCocone {X : SSet.{u}} (p : X ⟶ S) :
    Cocone (flatOverCellDiag p) where
  pt := MarkedSSetOver.mk (flat.obj X) p
  ι :=
    { app := fun n ↦ Over.homMk (flat.map ((SSet.relativeCellComplex X).incl.app n.down))
        (MarkedSSet.hom_ext rfl)
      naturality := fun {m n} f ↦ Over.OverMorphism.ext (MarkedSSet.hom_ext (by
        have hnat := (SSet.relativeCellComplex X).incl.naturality (homOfLE f.down.down)
        change (SSet.relativeCellComplex X).F.map (homOfLE f.down.down) ≫
          (SSet.relativeCellComplex X).incl.app n.down =
          (SSet.relativeCellComplex X).incl.app m.down ≫ 𝟙 _
        exact hnat)) }

private def isColimit_flatOverCellCocone {X : SSet.{u}} (p : X ⟶ S) :
    IsColimit (flatOverCellCocone p) := by
  apply isColimit_markedOver_of_forget
  let c₀ : Cocone (SSet.relativeCellComplex X).F :=
    { pt := X, ι := (SSet.relativeCellComplex X).incl }
  let hc₀ : IsColimit c₀ := (SSet.relativeCellComplex X).isColimit
  let hflat : IsColimit (flat.mapCocone c₀) := isColimitOfPreserves flat hc₀
  let toFlatCocone (s : Cocone (flatOverCellDiag p ⋙ Over.forget (sharp.obj S))) :
      Cocone ((SSet.relativeCellComplex X).F ⋙ flat) :=
    { pt := s.pt
      ι :=
        { app := fun n ↦ s.ι.app ⟨n⟩
          naturality := fun {m n} f ↦ s.ι.naturality ⟨⟨leOfHom (X := ℕ) f⟩⟩ } }
  refine
    { desc := fun s ↦ hflat.desc (toFlatCocone s)
      fac := fun s ⟨n⟩ ↦ hflat.fac (toFlatCocone s) n
      uniq := fun s m hm ↦ hflat.uniq (toFlatCocone s) m fun n ↦ hm ⟨n⟩ }

private theorem absoluteCartesianEquivalences_app_of_iso
    {C : Type*} [Category C] {F G : C ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X Y : C} (e : X ≅ Y) (h : absoluteCartesianEquivalences (η.app X)) :
    absoluteCartesianEquivalences (η.app Y) := by
  have he : η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom := by
    rw [← η.naturality e.hom, ← Category.assoc, ← F.map_comp, e.inv_hom_id, F.map_id,
      Category.id_comp]
  rw [he]
  exact absoluteCartesianEquivalences.comp_mem _ _ (absoluteCartesianEquivalences.of_isIso _)
    (absoluteCartesianEquivalences.comp_mem _ _ h (absoluteCartesianEquivalences.of_isIso _))

private theorem absoluteCartesianEquivalences_app_sigma
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G) {I : Type u} (A : I → MarkedSSetOver S)
    (hA : ∀ i, absoluteCartesianEquivalences (η.app (A i))) :
    absoluteCartesianEquivalences (η.app (∐ A)) := by
  have hF : IsColimit (Cofan.mk (F.obj (∐ A)) fun i ↦ F.map (Limits.Sigma.ι A i)) :=
    isColimitOfHasCoproductOfPreservesColimit F A
  have hG : IsColimit (Cofan.mk (G.obj (∐ A)) fun i ↦ G.map (Limits.Sigma.ι A i)) :=
    isColimitOfHasCoproductOfPreservesColimit G A
  let eF : (∐ fun i ↦ F.obj (A i)) ≅ F.obj (∐ A) :=
    (coproductIsCoproduct (fun i ↦ F.obj (A i))).coconePointUniqueUpToIso hF
  let eG : (∐ fun i ↦ G.obj (A i)) ≅ G.obj (∐ A) :=
    (coproductIsCoproduct (fun i ↦ G.obj (A i))).coconePointUniqueUpToIso hG
  have hcomm : eF.hom ≫ η.app (∐ A) = (Limits.Sigma.map fun i ↦ η.app (A i)) ≫ eG.hom := by
    apply Limits.Sigma.hom_ext
    intro i
    have h1 : Limits.Sigma.ι (fun j ↦ F.obj (A j)) i ≫ eF.hom = F.map (Limits.Sigma.ι A i) :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hF ⟨i⟩
    have h2 : Limits.Sigma.ι (fun j ↦ G.obj (A j)) i ≫ eG.hom = G.map (Limits.Sigma.ι A i) :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hG ⟨i⟩
    rw [← Category.assoc, h1, η.naturality, Limits.Sigma.ι_map_assoc, h2]
  apply absoluteCartesianEquivalences.of_precomp eF.hom _ (absoluteCartesianEquivalences.of_isIso _)
  rw [hcomm]
  exact absoluteCartesianEquivalences.comp_mem _ _
    (absoluteCartesianEquivalences_sigmaMap _ hA) (absoluteCartesianEquivalences.of_isIso _)

private theorem absoluteCartesianEquivalences_app_isPushout
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G)
    (hFcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B), cofibrationsOver S i → cofibrations (F.map i))
    (hGcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B), cofibrationsOver S i → cofibrations (G.map i))
    {A B C D : MarkedSSetOver S} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D}
    (sq : IsPushout f g i j) (hf : cofibrationsOver S f)
    (hA : absoluteCartesianEquivalences (η.app A))
    (hB : absoluteCartesianEquivalences (η.app B))
    (hC : absoluteCartesianEquivalences (η.app C)) :
    absoluteCartesianEquivalences (η.app D) :=
  absoluteCartesianEquivalences_of_isPushout_cube (sq.map F) (sq.map G)
    (hFcof f hf) (hGcof f hf) (η.naturality f) (η.naturality g)
    (η.naturality i) (η.naturality j) hA hB hC

private theorem isPushout_markedOver_flat_attach {X : SSet.{u}} (p : X ⟶ S) (n : ℕ) :
    let e := (Subcomplex.ι (⊥ : X.Subcomplex))
    let I := SSet.relativeCellComplexOfMono.Cell e n
    let A : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (flat.obj (∂Δ[n] : SSet.{u}))
        (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫ (SSet.skeletonOfMono e n).ι ≫ p)
    let B : I → MarkedSSetOver S := fun idx ↦
      MarkedSSetOver.mk (flat.obj (Δ[n] : SSet.{u}))
        (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n ≫
          (SSet.skeletonOfMono e (n + 1)).ι ≫ p)
    let f : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun idx ↦
      Over.homMk (flat.map (SSet.boundary n).ι) (by
        apply MarkedSSet.hom_ext
        have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
        have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
        simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
          SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
        have hmono : SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι =
            (SSet.skeletonOfMono e n).ι := Subcomplex.homOfLE_ι _
        change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
          SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
          idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
            (SSet.skeletonOfMono e n).ι ≫ p
        rw [← Category.assoc idx.ιSigmaStdSimplex, ← Category.assoc (SSet.boundary n).ι,
          ← hidx, Category.assoc, Category.assoc, reassoc_of% hmono])
    let g : (∐ A) ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let i : (∐ B) ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
        ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Limits.Sigma.desc fun idx ↦
        Over.homMk (flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
          (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let j : MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) ⟶
        MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
          ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Over.homMk (flat.map (SSet.relativeCellComplexOfMono.r e n))
        (MarkedSSet.hom_ext (by
          change SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
            (SSet.skeletonOfMono e n).ι ≫ p
          rw [← Category.assoc, Subcomplex.homOfLE_ι]))
    IsPushout f g i j ∧ cofibrationsOver S f := by
  intro e I A B f g i j
  have hw : f ≫ i = g ≫ j := by
    apply Limits.Sigma.hom_ext
    intro idx
    let fIdx : A idx ⟶ B idx := Over.homMk (flat.map (SSet.boundary n).ι) (by
      apply MarkedSSet.hom_ext
      have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
      have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
      simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
        SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
      have hmono : SSet.relativeCellComplexOfMono.r e n ≫ (SSet.skeletonOfMono e (n + 1)).ι =
          (SSet.skeletonOfMono e n).ι := Subcomplex.homOfLE_ι _
      change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫
        SSet.relativeCellComplexOfMono.b e n ≫ (SSet.skeletonOfMono e (n + 1)).ι ≫ p =
        idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n ≫
          (SSet.skeletonOfMono e n).ι ≫ p
      rw [← Category.assoc idx.ιSigmaStdSimplex, ← Category.assoc (SSet.boundary n).ι,
        ← hidx, Category.assoc, Category.assoc, reassoc_of% hmono])
    let iIdx : B idx ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e (n + 1)))
        ((SSet.skeletonOfMono e (n + 1)).ι ≫ p) :=
      Over.homMk (flat.map (idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n))
        (MarkedSSet.hom_ext (Category.assoc _ _ _))
    let gIdx : A idx ⟶ MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono e n))
        ((SSet.skeletonOfMono e n).ι ≫ p) :=
      Over.homMk (flat.map (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n))
        (MarkedSSet.hom_ext (Category.assoc _ _ _))
    have hL : Limits.Sigma.ι A idx ≫ f ≫ i = fIdx ≫ iIdx :=
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ i) (Limits.Sigma.ι_map _ idx)).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg (fIdx ≫ ·) (Limits.Sigma.ι_comp_desc _ idx)
    have hR : Limits.Sigma.ι A idx ≫ g ≫ j = gIdx ≫ j := by
      rw [Limits.Sigma.ι_comp_desc_assoc]
    rw [hL, hR]
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    have hsq := (SSet.relativeCellComplexOfMono.isPushout e n).w
    have hidx := congrArg (idx.ιSigmaBoundary ≫ ·) hsq
    simp only [SSet.relativeCellComplexOfMono.Cell.ιSigmaBoundary,
      SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc] at hidx
    change (SSet.boundary n).ι ≫ idx.ιSigmaStdSimplex ≫ SSet.relativeCellComplexOfMono.b e n =
      (idx.ιSigmaBoundary ≫ SSet.relativeCellComplexOfMono.t e n) ≫
        SSet.relativeCellComplexOfMono.r e n
    simpa only [Category.assoc] using hidx.symm
  let U := Over.forget (sharp.obj S)
  let hA : IsColimit (Cofan.mk (∐ A).left.obj fun idx ↦ (Limits.Sigma.ι A idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) A
  let hB : IsColimit (Cofan.mk (∐ B).left.obj fun idx ↦ (Limits.Sigma.ι B idx).left.hom) :=
    isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) B
  let eA : SSet.relativeCellComplexOfMono.sigmaBoundary e n ≅ (∐ A).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (∂Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hA
  let eB : SSet.relativeCellComplexOfMono.sigmaStdSimplex e n ≅ (∐ B).left.obj :=
    (coproductIsCoproduct (fun _ : I ↦ (Δ[n] : SSet.{u}))).coconePointUniqueUpToIso hB
  have hf_comm : eA.hom ≫ f.left.hom = SSet.relativeCellComplexOfMono.l e n ≫ eB.hom := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h1, SSet.relativeCellComplexOfMono.l, Limits.Sigma.ι_map_assoc, h2]
    change (Limits.Sigma.ι A idx ≫ f).left.hom =
      (SSet.boundary n).ι ≫ (Limits.Sigma.ι B idx).left.hom
    rw [Limits.Sigma.ι_map]
    rfl
  have hg_comm : eA.hom ≫ g.left.hom = SSet.relativeCellComplexOfMono.t e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h1 : idx.ιSigmaBoundary ≫ eA.hom = (Limits.Sigma.ι A idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hA ⟨idx⟩
    rw [← Category.assoc, h1]
    change (Limits.Sigma.ι A idx ≫ g).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hi_comm : eB.hom ≫ i.left.hom = SSet.relativeCellComplexOfMono.b e n := by
    apply Limits.Sigma.hom_ext
    intro idx
    have h2 : idx.ιSigmaStdSimplex ≫ eB.hom = (Limits.Sigma.ι B idx).left.hom :=
      (coproductIsCoproduct _).comp_coconePointUniqueUpToIso_hom hB ⟨idx⟩
    rw [← Category.assoc, h2]
    change (Limits.Sigma.ι B idx ≫ i).left.hom = _
    rw [Limits.Sigma.ι_comp_desc]
    rfl
  have hpush_sset : IsPushout f.left.hom g.left.hom i.left.hom j.left.hom := by
    have hbase := (SSet.relativeCellComplexOfMono.isPushout e n).flip
    exact IsPushout.of_iso hbase eA eB (Iso.refl _) (Iso.refl _)
      hf_comm.symm ((Category.comp_id _).trans hg_comm.symm)
      ((Category.comp_id _).trans hi_comm.symm) (by simp [j])
  have hpush_marked : IsPushout f.left g.left i.left j.left := by
    refine isPushout_of_isPushout_hom hpush_sset (fun k hk ↦ Or.inr (Or.inr ?_))
    obtain ⟨v, rfl⟩ := hk
    exact ⟨v, rfl⟩
  have hmono_f : Mono f.left.hom := by
    have : Mono (SSet.relativeCellComplexOfMono.l e n) := inferInstance
    have hfac : f.left.hom = eA.inv ≫ SSet.relativeCellComplexOfMono.l e n ≫ eB.hom := by
      rw [← hf_comm, Iso.inv_hom_id_assoc]
    rw [hfac]
    infer_instance
  exact ⟨isPushout_markedOver_of_forget hw hpush_marked, (cofibrations_iff f.left).2 hmono_f⟩

private theorem isPushout_markedOver_addMarks (M : MarkedSSetOver S) :
    let E := M.left.marked
    let A : E → MarkedSSetOver S := fun e ↦
      MarkedSSetOver.mk (flat.obj (Δ[1] : SSet.{u})) (e.1 ≫ M.hom.hom)
    let B : E → MarkedSSetOver S := fun e ↦
      MarkedSSetOver.mk (sharp.obj (Δ[1] : SSet.{u})) (e.1 ≫ M.hom.hom)
    let f : (∐ A) ⟶ (∐ B) := Limits.Sigma.map fun _ ↦
      Over.homMk (flatToSharp.app (Δ[1] : SSet.{u})) (MarkedSSet.hom_ext (Category.id_comp _))
    let g : (∐ A) ⟶ MarkedSSetOver.mk (flat.obj M.left.obj) M.hom.hom :=
      Limits.Sigma.desc fun e ↦ Over.homMk (flat.map e.1) (MarkedSSet.hom_ext rfl)
    let i : (∐ B) ⟶ M :=
      Limits.Sigma.desc fun e ↦ Over.homMk (sharpEdge e.1 e.2) (MarkedSSet.hom_ext rfl)
    let j : MarkedSSetOver.mk (flat.obj M.left.obj) M.hom.hom ⟶ M :=
      Over.homMk ((flatHomEquiv M.left.obj M.left).symm (𝟙 _)) (MarkedSSet.hom_ext (Category.id_comp _))
    IsPushout f g i j ∧ cofibrationsOver S f := by
  intro E A B f g i j
  have hw : f ≫ i = g ≫ j := by
    apply Limits.Sigma.hom_ext
    intro e
    apply Over.OverMorphism.ext
    apply MarkedSSet.hom_ext
    change ((Limits.Sigma.ι A e ≫ f) ≫ i).left.hom = ((Limits.Sigma.ι A e ≫ g) ≫ j).left.hom
    rw [Category.assoc, Limits.Sigma.ι_map_assoc, Limits.Sigma.ι_comp_desc,
      Category.assoc, Limits.Sigma.ι_comp_desc_assoc]
    change 𝟙 _ ≫ e.1 = e.1 ≫ 𝟙 _
    simp
  let U := Over.forget (sharp.obj S)
  have hf_iso : IsIso f.left.hom := by
    let hA : IsColimit (Cofan.mk (∐ A).left.obj fun e ↦ (Limits.Sigma.ι A e).left.hom) :=
      isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) A
    let hB : IsColimit (Cofan.mk (∐ B).left.obj fun e ↦ (Limits.Sigma.ι B e).left.hom) :=
      isColimitOfHasCoproductOfPreservesColimit (U ⋙ forget) B
    let eiso : (∐ A).left.obj ≅ (∐ B).left.obj := hA.coconePointUniqueUpToIso hB
    have heq : f.left.hom = eiso.hom := by
      apply hA.hom_ext
      intro ⟨e⟩
      have h1 : (Limits.Sigma.ι A e).left.hom ≫ f.left.hom = (Limits.Sigma.ι B e).left.hom := by
        change (Limits.Sigma.ι A e ≫ f).left.hom = _
        rw [Limits.Sigma.ι_map]
        exact Category.id_comp _
      exact h1.trans (hA.comp_coconePointUniqueUpToIso_hom hB ⟨e⟩).symm
    rw [heq]
    infer_instance
  have hj_iso : IsIso j.left.hom := inferInstanceAs (IsIso (𝟙 M.left.obj))
  have hpush_sset : IsPushout f.left.hom g.left.hom i.left.hom j.left.hom :=
    IsPushout.of_horiz_isIso ⟨congrArg (fun k ↦ k.left.hom) hw⟩
  have hpush_marked : IsPushout f.left g.left i.left j.left := by
    refine isPushout_of_isPushout_hom hpush_sset fun e he ↦ Or.inl ?_
    refine ⟨(Limits.Sigma.ι B ⟨e, he⟩).left.hom, ?_, ?_⟩
    · have hm : (𝟙 (Δ[1] : SSet.{u})) ∈ (B ⟨e, he⟩).left.marked := trivial
      have hmap := (Limits.Sigma.ι B ⟨e, he⟩).left.map_mem hm
      simpa only [Category.id_comp] using hmap
    · change (Limits.Sigma.ι B ⟨e, he⟩ ≫ i).left.hom = e
      rw [Limits.Sigma.ι_comp_desc]
      rfl
  exact ⟨isPushout_markedOver_of_forget hw hpush_marked,
    (cofibrations_iff f.left).2 (inferInstance : Mono f.left.hom)⟩

private abbrev flatOverCellArrowDiag {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X : SSet.{u}} (p : X ⟶ S) : ULift.{u} ℕ ⥤ Arrow MarkedSSet.{u} where
  obj n := Arrow.mk (η.app ((flatOverCellDiag p).obj n))
  map f := Arrow.homMk (F.map ((flatOverCellDiag p).map f))
    (G.map ((flatOverCellDiag p).map f)) (η.naturality _)
  map_id _ := Arrow.hom_ext _ _ (F.map_id _) (G.map_id _)
  map_comp _ _ := Arrow.hom_ext _ _
    (by
      change F.map ((flatOverCellDiag p).map (_ ≫ _)) =
        F.map ((flatOverCellDiag p).map _) ≫ F.map ((flatOverCellDiag p).map _)
      rw [Functor.map_comp, Functor.map_comp])
    (by
      change G.map ((flatOverCellDiag p).map (_ ≫ _)) =
        G.map ((flatOverCellDiag p).map _) ≫ G.map ((flatOverCellDiag p).map _)
      rw [Functor.map_comp, Functor.map_comp])

private abbrev flatOverCellArrowCocone {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}} (η : F ⟶ G)
    {X : SSet.{u}} (p : X ⟶ S) : Cocone (flatOverCellArrowDiag η p) where
  pt := Arrow.mk (η.app (MarkedSSetOver.mk (flat.obj X) p))
  ι :=
    { app := fun n ↦ Arrow.homMk (F.map ((flatOverCellCocone p).ι.app n))
        (G.map ((flatOverCellCocone p).ι.app n)) (η.naturality _)
      naturality := fun {m n} f ↦ Arrow.hom_ext _ _
        (by
          change F.map ((flatOverCellDiag p).map f) ≫
            F.map ((flatOverCellCocone p).ι.app n) =
            F.map ((flatOverCellCocone p).ι.app m) ≫ 𝟙 _
          rw [← F.map_comp, Category.comp_id, (flatOverCellCocone p).w f])
        (by
          change G.map ((flatOverCellDiag p).map f) ≫
            G.map ((flatOverCellCocone p).ι.app n) =
            G.map ((flatOverCellCocone p).ι.app m) ≫ 𝟙 _
          rw [← G.map_comp, Category.comp_id, (flatOverCellCocone p).w f]) }

private def isColimit_flatOverCellArrowCocone
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G) {X : SSet.{u}} (p : X ⟶ S) :
    IsColimit (flatOverCellArrowCocone η p) := by
  let hFc : IsColimit (F.mapCocone (flatOverCellCocone p)) :=
    isColimitOfPreserves F (isColimit_flatOverCellCocone p)
  let hGc : IsColimit (G.mapCocone (flatOverCellCocone p)) :=
    isColimitOfPreserves G (isColimit_flatOverCellCocone p)
  let mkL (s : Cocone (flatOverCellArrowDiag η p)) : Cocone (flatOverCellDiag p ⋙ F) :=
    { pt := s.pt.left
      ι :=
        { app := fun n ↦ (s.ι.app n).left
          naturality := fun {m n} f ↦ by
            have h := congrArg Arrow.Hom.left (s.ι.naturality f)
            exact h.trans (Category.comp_id _) } }
  let mkR (s : Cocone (flatOverCellArrowDiag η p)) : Cocone (flatOverCellDiag p ⋙ G) :=
    { pt := s.pt.right
      ι :=
        { app := fun n ↦ (s.ι.app n).right
          naturality := fun {m n} f ↦ by
            have h := congrArg Arrow.Hom.right (s.ι.naturality f)
            exact h.trans (Category.comp_id _) } }
  refine
    { desc := fun s ↦ Arrow.homMk (hFc.desc (mkL s)) (hGc.desc (mkR s)) (by
        apply hFc.hom_ext
        intro n
        have hL : F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s) = (s.ι.app n).left :=
          hFc.fac (mkL s) n
        have hR : G.map ((flatOverCellCocone p).ι.app n) ≫ hGc.desc (mkR s) = (s.ι.app n).right :=
          hGc.fac (mkR s) n
        have hw : (s.ι.app n).left ≫ s.pt.hom =
            η.app ((flatOverCellDiag p).obj n) ≫ (s.ι.app n).right :=
          Arrow.w (s.ι.app n)
        have hnat : F.map ((flatOverCellCocone p).ι.app n) ≫
            η.app (MarkedSSetOver.mk (flat.obj X) p) =
            η.app ((flatOverCellDiag p).obj n) ≫ G.map ((flatOverCellCocone p).ι.app n) :=
          η.naturality ((flatOverCellCocone p).ι.app n)
        calc
          F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s) ≫ s.pt.hom
            = (F.map ((flatOverCellCocone p).ι.app n) ≫ hFc.desc (mkL s)) ≫ s.pt.hom :=
              (Category.assoc _ _ _).symm
          _ = (s.ι.app n).left ≫ s.pt.hom := congrArg (· ≫ s.pt.hom) hL
          _ = η.app ((flatOverCellDiag p).obj n) ≫ (s.ι.app n).right := hw
          _ = η.app ((flatOverCellDiag p).obj n) ≫
                G.map ((flatOverCellCocone p).ι.app n) ≫ hGc.desc (mkR s) :=
              congrArg (η.app ((flatOverCellDiag p).obj n) ≫ ·) hR.symm
          _ = (η.app ((flatOverCellDiag p).obj n) ≫
                G.map ((flatOverCellCocone p).ι.app n)) ≫ hGc.desc (mkR s) :=
              (Category.assoc _ _ _).symm
          _ = (F.map ((flatOverCellCocone p).ι.app n) ≫
                η.app (MarkedSSetOver.mk (flat.obj X) p)) ≫ hGc.desc (mkR s) :=
              congrArg (· ≫ hGc.desc (mkR s)) hnat.symm
          _ = F.map ((flatOverCellCocone p).ι.app n) ≫
                η.app (MarkedSSetOver.mk (flat.obj X) p) ≫ hGc.desc (mkR s) :=
              Category.assoc _ _ _)
      fac := fun s n ↦ Arrow.hom_ext _ _ (hFc.fac (mkL s) n) (hGc.fac (mkR s) n)
      uniq := fun s m hm ↦ Arrow.hom_ext _ _
        (hFc.uniq (mkL s) m.left fun n ↦ congrArg Arrow.Hom.left (hm n))
        (hGc.uniq (mkR s) m.right fun n ↦ congrArg Arrow.Hom.right (hm n)) }

/-- **Cellular induction in `MarkedSSetOver S`.** Let `F, G : MarkedSSetOver S ⥤ MarkedSSet`
preserve all small colimits, send cofibrations to cofibrations, and send slice maps whose
underlying marked map is marked anodyne to absolute Cartesian equivalences. Then a natural
transformation `η : F ⟶ G` is an absolute Cartesian equivalence at every object of
`MarkedSSetOver S` once it is one at `Δ[0]♭`, `Δ[1]♭`, and `Δ[1]♯` over `S`. -/
theorem absoluteCartesianEquivalences_markedOver_of_edge
    {F G : MarkedSSetOver S ⥤ MarkedSSet.{u}}
    [PreservesColimitsOfSize.{u, u} F] [PreservesColimitsOfSize.{u, u} G]
    (η : F ⟶ G)
    (hFcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      cofibrationsOver S i → cofibrations (F.map i))
    (hGcof : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      cofibrationsOver S i → cofibrations (G.map i))
    (hFanod : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      markedAnodyne i.left → absoluteCartesianEquivalences (F.map i))
    (hGanod : ∀ {A B : MarkedSSetOver S} (i : A ⟶ B),
      markedAnodyne i.left → absoluteCartesianEquivalences (G.map i))
    (h0 : ∀ p : (Δ[0] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[0]) p)))
    (h1flat : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[1]) p)))
    (h1sharp : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (sharp.obj Δ[1]) p)))
    (M : MarkedSSetOver S) :
    absoluteCartesianEquivalences (η.app M) := by
  have hinit : ∀ E : MarkedSSetOver S, IsInitial E → absoluteCartesianEquivalences (η.app E) := by
    intro E hE
    have hFE : IsInitial (F.obj E) := hE.isInitialObj F E
    have hGE : IsInitial (G.obj E) := hE.isInitialObj G E
    have : IsIso (η.app E) := ⟨⟨hGE.to (F.obj E), hFE.hom_ext _ _, hGE.hom_ext _ _⟩⟩
    exact absoluteCartesianEquivalences.of_isIso (η.app E)
  have hskel : ∀ (n : ℕ) (X : SSet.{u}) (p : X ⟶ S),
      absoluteCartesianEquivalences
        (η.app (MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) n))
          ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) n).ι ≫ p))) := by
    intro n
    induction n with
    | zero =>
      intro X p
      apply hinit
      have hbot : IsInitial (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) 0 : SSet.{u}) :=
        Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm
      have hflat : IsInitial (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : X.Subcomplex)) 0 : SSet.{u})) :=
        hbot.isInitialObj flat _
      exact IsInitial.ofUniqueHom
        (fun Y ↦ Over.homMk (hflat.to Y.left) (hflat.hom_ext _ _))
        (fun Y m ↦ Over.OverMorphism.ext (hflat.hom_ext _ _))
    | succ n ih =>
      have hdim_lt : ∀ (Y : SSet.{u}) [Y.HasDimensionLT n] (q : Y ⟶ S),
          absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Y) q)) := by
        intro Y _ q
        have ht : SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n = ⊤ := by
          apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
          intro d hd a _
          rw [SSet.skeletonOfMono_obj_eq_top _ hd]
          exact Set.mem_univ a
        let isoY : (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n : SSet.{u}) ≅ Y :=
          Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso Y
        let isoOver : MarkedSSetOver.mk (flat.obj (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n))
            ((SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n).ι ≫ q) ≅
            MarkedSSetOver.mk (flat.obj Y) q :=
          Over.isoMk (flat.mapIso isoY) (by
            apply MarkedSSet.hom_ext
            change isoY.hom ≫ q = (SSet.skeletonOfMono (Subcomplex.ι (⊥ : Y.Subcomplex)) n).ι ≫ q
            simp [isoY])
        exact absoluteCartesianEquivalences_app_of_iso η isoOver (ih Y q)
      have hstd : ∀ q : (Δ[n] : SSet.{u}) ⟶ S,
          absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj Δ[n]) q)) := by
        intro q
        match n with
        | 0 => exact h0 q
        | 1 => exact h1flat q
        | k + 2 =>
          -- The spine of `Δ[k + 2]` is the necklace of `List.replicate (k + 2) 1`.
          obtain ⟨L, hL, hL1⟩ : ∃ L : List ℕ, L.sum = k + 2 ∧ ∀ m ∈ L, m ≤ 1 :=
            ⟨List.replicate (k + 2) 1, by simp, fun m hm ↦ (List.eq_of_mem_replicate hm).le⟩
          have h2 : 2 ≤ L.sum := by omega
          generalize k + 2 = N at q hdim_lt hL
          subst hL
          let sp : MarkedSSetOver S :=
            MarkedSSetOver.mk (flat.obj (necklaceSubcomplex.{u} L))
              ((necklaceSubcomplex.{u} L).ι ≫ q)
          let inc : sp ⟶ MarkedSSetOver.mk (flat.obj Δ[L.sum]) q :=
            Over.homMk (flat.map (necklaceSubcomplex.{u} L).ι) (MarkedSSet.hom_ext rfl)
          have hanod : markedAnodyne inc.left :=
            markedAnodyne_flat_map (innerAnodyneExtensions_necklaceSubcomplex_ι L)
          have := hasDimensionLT_necklaceSubcomplex_two.{u} L hL1
          have hsp_dim : (necklaceSubcomplex.{u} L : SSet.{u}).HasDimensionLT L.sum :=
            SSet.hasDimensionLT_of_le _ 2 L.sum h2
          have hsp : absoluteCartesianEquivalences (η.app sp) := hdim_lt _ _
          have hnat := η.naturality inc
          apply absoluteCartesianEquivalences.of_precomp (F.map inc) _ (hFanod inc hanod)
          rw [hnat]
          exact absoluteCartesianEquivalences.comp_mem _ _ hsp (hGanod inc hanod)
      intro X p
      obtain ⟨hpo, hcof⟩ := isPushout_markedOver_flat_attach p n
      exact absoluteCartesianEquivalences_app_isPushout η hFcof hGcof hpo hcof
        (absoluteCartesianEquivalences_app_sigma η _ fun _ ↦ hdim_lt (∂Δ[n] : SSet.{u}) _)
        (absoluteCartesianEquivalences_app_sigma η _ fun _ ↦ hstd _)
        (ih X p)
  have hflat : ∀ (X : SSet.{u}) (p : X ⟶ S),
      absoluteCartesianEquivalences (η.app (MarkedSSetOver.mk (flat.obj X) p)) := by
    intro X p
    let instFilt : CategoryTheory.IsFiltered (ULift.{u} ℕ) :=
      { cocone_objs := fun m n ↦
          ⟨⟨max m.down n.down⟩, ⟨⟨Nat.le_max_left _ _⟩⟩, ⟨⟨Nat.le_max_right _ _⟩⟩, trivial⟩
        cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
        nonempty := ⟨⟨0⟩⟩ }
    exact @absoluteCartesianEquivalences_of_isColimit_filtered (ULift.{u} ℕ) _ instFilt
      (flatOverCellArrowDiag η p) (flatOverCellArrowCocone η p)
      (isColimit_flatOverCellArrowCocone η p)
      (fun n ↦ hskel n.down X p)
  obtain ⟨hpo, hcof⟩ := isPushout_markedOver_addMarks M
  exact absoluteCartesianEquivalences_app_isPushout η hFcof hGcof hpo hcof
    (absoluteCartesianEquivalences_app_sigma η _ fun e ↦ h1flat (e.1 ≫ M.hom.hom))
    (absoluteCartesianEquivalences_app_sigma η _ fun e ↦ h1sharp (e.1 ≫ M.hom.hom))
    (hflat M.left.obj M.hom.hom)

end MarkedSSet

/-! ### Two-variable cellular reduction of HTT Proposition 3.2.1.13 -/

section ProductReduction

variable {S S' : SSet.{u}} {B B' : SmallSimplicialCategory.{u}}
  (φ : coherentRealization.obj S ⟶ B) (φ' : coherentRealization.obj S' ⟶ B')

private theorem cofibrations_whiskerRight {A C : MarkedSSet.{u}} (f : A ⟶ C)
    (hf : MarkedSSet.cofibrations f) (K : MarkedSSet.{u}) :
    MarkedSSet.cofibrations (f ▷ K) := by
  change Mono (f ▷ K).hom
  rw [MarkedSSet.whiskerRight_hom]
  have : Mono f.hom := (MarkedSSet.cofibrations_iff f).1 hf
  refine ⟨fun {Z} g h heq ↦ ?_⟩
  let g' : Z ⟶ A.obj ⊗ K.obj := g
  let h' : Z ⟶ A.obj ⊗ K.obj := h
  change g' ≫ (f.hom ▷ K.obj) = h' ≫ (f.hom ▷ K.obj) at heq
  apply CartesianMonoidalCategory.hom_ext g' h'
  · have h1 := congrArg (· ≫ fst C.obj K.obj) heq
    rw [Category.assoc, whiskerRight_fst, Category.assoc, whiskerRight_fst,
      ← Category.assoc, ← Category.assoc] at h1
    exact (cancel_mono f.hom).1 h1
  · have h2 := congrArg (· ≫ snd C.obj K.obj) heq
    rw [Category.assoc, whiskerRight_snd, Category.assoc, whiskerRight_snd] at h2
    exact h2

private theorem cofibrations_whiskerLeft (K : MarkedSSet.{u}) {A C : MarkedSSet.{u}} (f : A ⟶ C)
    (hf : MarkedSSet.cofibrations f) :
    MarkedSSet.cofibrations (K ◁ f) := by
  change Mono (K ◁ f).hom
  rw [MarkedSSet.whiskerLeft_hom]
  have : Mono f.hom := (MarkedSSet.cofibrations_iff f).1 hf
  refine ⟨fun {Z} g h heq ↦ ?_⟩
  let g' : Z ⟶ K.obj ⊗ A.obj := g
  let h' : Z ⟶ K.obj ⊗ A.obj := h
  change g' ≫ (K.obj ◁ f.hom) = h' ≫ (K.obj ◁ f.hom) at heq
  apply CartesianMonoidalCategory.hom_ext g' h'
  · have h1 := congrArg (· ≫ fst K.obj C.obj) heq
    rw [Category.assoc, whiskerLeft_fst, Category.assoc, whiskerLeft_fst] at h1
    exact h1
  · have h2 := congrArg (· ≫ snd K.obj C.obj) heq
    rw [Category.assoc, whiskerLeft_snd, Category.assoc, whiskerLeft_snd,
      ← Category.assoc, ← Category.assoc] at h2
    exact (cancel_mono f.hom).1 h2

private instance preservesColimitsOfSize_tensorRight_marked (K : MarkedSSet.{u}) :
    PreservesColimitsOfSize.{u, u} (MonoidalCategory.tensorRight K) := by
  let e : MonoidalCategory.tensorLeft K ≅ MonoidalCategory.tensorRight K :=
    NatIso.ofComponents (fun X ↦ β_ K X) (fun f ↦ BraidedCategory.braiding_naturality_right K f)
  exact ((ihom.adjunction K).ofNatIsoLeft e).leftAdjoint_preservesColimits

/-- Reduction of HTT Proposition 3.2.1.13 in the first variable `M`: for fixed `M'` and
`(x, x')`, it suffices to prove the comparison is an absolute Cartesian equivalence when
`M` is `Δ[0]♭`, `Δ[1]♭`, or `Δ[1]♯` over `S`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_left
    (M' : MarkedSSetOver S') (x : SimplicialCategoryProduct.obj B B')
    (h0 : ∀ p : (Δ[0] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) M') x))
    (h1flat : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p) M') x))
    (h1sharp : ∀ p : (Δ[1] : SSet.{u}) ⟶ S,
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p) M') x))
    (M : MarkedSSetOver S) :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) := by
  let F : MarkedSSetOver S ⥤ MarkedSSet.{u} :=
    MarkedSSet.exteriorProduct M' ⋙
      coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ') ⋙
      MarkedSimplicialPresheafDiagram.evaluateAt x
  let K : MarkedSSet.{u} := ((coherentMarkedStraighteningFunctor φ').obj M').value x.2
  let G : MarkedSSetOver S ⥤ MarkedSSet.{u} :=
    coherentMarkedStraighteningFunctor φ ⋙
      MarkedSimplicialPresheafDiagram.evaluateAt x.1 ⋙
      MonoidalCategory.tensorRight K
  let η : F ⟶ G :=
    { app := fun M ↦ MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M M') x
      naturality := fun {M N} f ↦ by
        have h := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
          (coherentMarkedStraighteningProductComparison_natural_left φ φ' f M')
        rw [MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
          MarkedSimplicialPresheafDiagram.component_id, tensorHom_id] at h
        exact h }
  exact MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge η
    (fun {A C} i hi ↦ projectiveCofibrations_component_cofibration _
      (coherentMarkedStraightening_map_projectiveCofibration _
        ((MarkedSSet.exteriorProduct M').map i)
        (cofibrations_whiskerRight i.left hi M'.left)) x)
    (fun {A C} i hi ↦ cofibrations_whiskerRight _
      (projectiveCofibrations_component_cofibration _
        (coherentMarkedStraightening_map_projectiveCofibration _ i hi) x.1) K)
    (fun {A C} i hi ↦ (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration _
        ((MarkedSSet.exteriorProduct M').map i)
        (MarkedSSet.markedAnodyne_whiskerRight hi M'.left)) x))
    (fun {A C} i hi ↦ MarkedSSet.absoluteCartesianEquivalences_whiskerRight
      (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
        (coherentMarkedStraightening_map_projectiveTrivialCofibration _ i hi) x.1) K)
    h0 h1flat h1sharp M

/-- Reduction of HTT Proposition 3.2.1.13 in the second variable `M'`: for fixed `M` and
`(x, x')`, it suffices to prove the comparison is an absolute Cartesian equivalence when
`M'` is `Δ[0]♭`, `Δ[1]♭`, or `Δ[1]♯` over `S'`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_right
    (M : MarkedSSetOver S) (x : SimplicialCategoryProduct.obj B B')
    (h0 : ∀ p' : (Δ[0] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) x))
    (h1flat : ∀ p' : (Δ[1] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (h1sharp : ∀ p' : (Δ[1] : SSet.{u}) ⟶ S',
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (M' : MarkedSSetOver S') :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) := by
  let F : MarkedSSetOver S' ⥤ MarkedSSet.{u} :=
    markedExteriorProductRightFunctor M ⋙
      coherentMarkedStraighteningFunctor (exteriorProductLabel φ φ') ⋙
      MarkedSimplicialPresheafDiagram.evaluateAt x
  let K : MarkedSSet.{u} := ((coherentMarkedStraighteningFunctor φ).obj M).value x.1
  let G : MarkedSSetOver S' ⥤ MarkedSSet.{u} :=
    coherentMarkedStraighteningFunctor φ' ⋙
      MarkedSimplicialPresheafDiagram.evaluateAt x.2 ⋙
      MonoidalCategory.tensorLeft K
  let η : F ⟶ G :=
    { app := fun M' ↦ MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M M') x
      naturality := fun {M' N'} g ↦ by
        have h := congrArg (fun k ↦ MarkedSimplicialPresheafDiagram.component k x)
          (coherentMarkedStraighteningProductComparison_natural_right φ φ' M g)
        rw [MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.component_comp,
          MarkedSimplicialPresheafDiagram.exteriorProductMap_component,
          MarkedSimplicialPresheafDiagram.component_id, id_tensorHom] at h
        exact h }
  let : PreservesColimitsOfSize.{u, u} (MonoidalCategory.tensorLeft K) :=
    (ihom.adjunction K).leftAdjoint_preservesColimits
  exact MarkedSSet.absoluteCartesianEquivalences_markedOver_of_edge η
    (fun {A C} i hi ↦ projectiveCofibrations_component_cofibration _
      (coherentMarkedStraightening_map_projectiveCofibration _
        ((markedExteriorProductRightFunctor M).map i)
        (cofibrations_whiskerLeft M.left i.left hi)) x)
    (fun {A C} i hi ↦ cofibrations_whiskerLeft K _
      (projectiveCofibrations_component_cofibration _
        (coherentMarkedStraightening_map_projectiveCofibration _ i hi) x.2))
    (fun {A C} i hi ↦ (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
      (coherentMarkedStraightening_map_projectiveTrivialCofibration _
        ((markedExteriorProductRightFunctor M).map i)
        (MarkedSSet.markedAnodyne_whiskerLeft hi M.left)) x))
    (fun {A C} i hi ↦ MarkedSSet.absoluteCartesianEquivalences_whiskerLeft K
      (projectiveTrivialCofibrations_le_objectwiseCartesianEquivalences _
        (coherentMarkedStraightening_map_projectiveTrivialCofibration _ i hi) x.2))
    h0 h1flat h1sharp M'

/-- Full two-variable reduction of HTT Proposition 3.2.1.13: it suffices to verify the
comparison on points `Δ[0]♭` (against any second factor) and on pairs of edges
`(Δ[1]♭/♯, Δ[1]♭/♯)`. -/
theorem coherentMarkedStraighteningProductComparison_cartesianEquivalence_of_point_and_edge
    (x : SimplicialCategoryProduct.obj B B')
    (hptL : ∀ (p : (Δ[0] : SSet.{u}) ⟶ S) (M' : MarkedSSetOver S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p) M') x))
    (hptR : ∀ (M : MarkedSSetOver S) (p' : (Δ[0] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ' M
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[0]) p')) x))
    (hff : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (hfs : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (hsf : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.flat.obj Δ[1]) p')) x))
    (hss : ∀ (p : (Δ[1] : SSet.{u}) ⟶ S) (p' : (Δ[1] : SSet.{u}) ⟶ S'),
      MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
        (coherentMarkedStraighteningProductComparison φ φ'
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p)
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj Δ[1]) p')) x))
    (M : MarkedSSetOver S) (M' : MarkedSSetOver S') :
    MarkedSSet.absoluteCartesianEquivalences (MarkedSimplicialPresheafDiagram.component
      (coherentMarkedStraighteningProductComparison φ φ' M M') x) :=
  coherentMarkedStraighteningProductComparison_cartesianEquivalence_left φ φ' M' x
    (fun p ↦ hptL p M')
    (fun p ↦ coherentMarkedStraighteningProductComparison_cartesianEquivalence_right φ φ' _ x
      (hptR _) (hff p) (hfs p) M')
    (fun p ↦ coherentMarkedStraighteningProductComparison_cartesianEquivalence_right φ φ' _ x
      (hptR _) (hsf p) (hss p) M')
    M

end ProductReduction

end

end HigherToposTheory
