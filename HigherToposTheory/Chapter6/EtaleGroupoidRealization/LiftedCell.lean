module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter5.CatInfinityEdgeFunctors
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter6.ArrowPullbacks
import LeanFormalizations.Quasicategories.ArrowHomotopyFull
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import HigherToposTheory.Chapter1.NerveHornFillers
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter7.LeftAdjointableSquares
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter6.EffectiveEpimorphismPullbacks

/-! HTT 6.3.5.13 (b″), p. 625. Terminal shift and mate orientation
following Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v
namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {Z S C D : SSet.{v}} {q : Z ⟶ S}

private def ReadsColumn (q : Z ⟶ S) (s : C ⟶ Z) (t : D ⟶ Z)
    (b : Δ[1] ⟶ S) (F : C ⟶ D) (K : C ⊗ Δ[1] ⟶ Z)
    (a : Σ G : D ⟶ C, mapHomotopyCategory F ⊣ mapHomotopyCategory G)
    (J : D ⊗ Δ[1] ⟶ Z) : Prop :=
  J ≫ q = snd D Δ[1] ≫ b ∧
  intervalFace D 0 ≫ J = a.1 ≫ s ∧ intervalFace D 1 ≫ J = t ∧
  (∀ y, IsCartesianEdge q (intervalEdge y ≫ J)) ∧
  ∀ (x : C _⦋0⦌) (y : D _⦋0⦌),
    ∃ d : Edge (s.app (op ⦋0⦌) x) (t.app (op ⦋0⦌) (F.app (op ⦋0⦌) x)),
      SSet.yonedaEquiv.symm d.edge = intervalEdge x ≫ K ∧
      ∃ j : Edge (s.app (op ⦋0⦌) (a.1.app (op ⦋0⦌) y)) (t.app (op ⦋0⦌) y),
        SSet.yonedaEquiv.symm j.edge = intervalEdge y ≫ J ∧
        SSet.yonedaEquiv.symm j.edge ≫ q = b ∧ IsCartesianEdge q (SSet.yonedaEquiv.symm j.edge) ∧
      ∀ φ : (mapHomotopyCategory F).obj (HomotopyCategory.mk x) ⟶ HomotopyCategory.mk y,
        homMk d ≫ (mapHomotopyCategory t).map φ =
          (mapHomotopyCategory s).map (a.2.homEquiv _ _ φ) ≫ homMk j

private theorem readCylinder (hq : IsCartesianFibration q)
    {M : IntervalCorrespondence C D} [IsIso M.source] [IsIso M.target]
    [M.total.Quasicategory] [InnerFibration M.projection] {F : C ⟶ D} {G : D ⟶ C}
    (A : M.Cylinder M.sourceInclusion (F ≫ M.targetInclusion))
    (hA : ∀ x, IsCocartesianEdge M.projection (intervalEdge x ≫ A.hom))
    (J : M.Cylinder (G ≫ M.sourceInclusion) M.targetInclusion)
    (hJ : ∀ y, IsCartesianEdge M.projection (intervalEdge y ≫ J.hom))
    {p : M.total ⟶ Z} {b : Δ[1] ⟶ S} (pb : IsPullback p M.projection q b)
    {s : C ⟶ Z} {t : D ⟶ Z} {K : C ⊗ Δ[1] ⟶ Z}
    (h₀ : M.sourceInclusion ≫ p = s) (h₁ : M.targetInclusion ≫ p = t)
    (hk : A.hom ≫ p = K) :
    ∃ U, ReadsColumn q s t b F K ⟨G, homotopyAdjunction A hA J hJ⟩ U := by
  subst s t K
  let : InnerFibration q := hq.innerFibration
  refine ⟨J.hom ≫ p, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, pb.w, ← Category.assoc, J.over]
  · rw [← Category.assoc, J.atSource, Category.assoc]
  · rw [← Category.assoc, J.atTarget]
  · intro y
    rw [← Category.assoc, ← hq.isCartesianEdge_iff_of_isPullback pb]
    exact hJ y
  intro x y
  refine ⟨(A.edge x).map p, ?_, (J.edge y).map p, ?_, ?_, ?_, ?_⟩
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Cylinder.yonedaEquiv_symm_edge,
      Category.assoc]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Cylinder.yonedaEquiv_symm_edge,
      Category.assoc]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Cylinder.yonedaEquiv_symm_edge,
      Category.assoc, pb.w, ← Category.assoc, Category.assoc _ J.hom, J.edge_over, Category.id_comp]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Cylinder.yonedaEquiv_symm_edge,
      ← hq.isCartesianEdge_iff_of_isPullback pb]
    exact hJ y
  intro φ
  let ψ := (homotopyAdjunction A hA J hJ).homEquiv _ _ φ
  have he := congrArg ((mapHomotopyCategory p).map)
    ((homotopyAdjunction_homEquiv_eq_iff A hA J hJ (x := x) (y := y) φ ψ).1 rfl)
  rw [Functor.map_comp, Functor.map_comp, mapHomotopyCategory_map_homMk,
    mapHomotopyCategory_map_homMk] at he
  rw [← mapHomotopyCategory_comp_map, ← mapHomotopyCategory_comp_map] at he
  exact he

variable {b : Δ[1] ⟶ S}
private theorem readColumn (hq : IsBicartesianFibration q)
    {s : C ⟶ Z} {t : C ⟶ Δ[0]} {s' : D ⟶ Z} {t' : D ⟶ Δ[0]}
    (hs : IsPullback s t q (pt 0 ≫ b)) (hs' : IsPullback s' t' q (pt 1 ≫ b))
    (F : C ⟶ D) (K : C ⊗ Δ[1] ⟶ Z)
    (hk : K ≫ q = snd C Δ[1] ≫ b)
    (h₀ : intervalFace C 0 ≫ K = s) (h₁ : intervalFace C 1 ≫ K = F ≫ s')
    (hc : ∀ x : C _⦋0⦌, IsCocartesianEdge q (intervalEdge x ≫ K)) :
    ∃ U, ReadsColumn q s s' b F K (columnAdjunction hq hs hs' F K hk h₀ h₁ hc) U := by
  let j := (columnEnd 0 hs).choose
  let k := (columnEnd 1 hs').choose
  let M : IntervalCorrespondence C D := ⟨_, pullback.snd q b, j.hom, k.hom,
    SSet.categoricalEquivalences.of_isIso _, SSet.categoricalEquivalences.of_isIso _⟩
  have pb := IsPullback.of_hasPullback q b
  have hm : IsCartesianFibration M.projection := isCartesianFibration_of_isPullback pb hq.1
  let : IsIso M.source := inferInstanceAs (IsIso j.hom)
  let : IsIso M.target := inferInstanceAs (IsIso k.hom)
  let : InnerFibration M.projection := hm.innerFibration
  let : M.total.Quasicategory := quasicategory_of_innerFibration M.projection
  unfold columnAdjunction
  refine readCylinder hq.1 (M := M) _ _ _ _ (p := pullback.fst q b) pb ?_ ?_ ?_
  · exact (columnEnd 0 hs).choose_spec
  · exact (columnEnd 1 hs').choose_spec
  · exact pullback.lift_fst K (snd C Δ[1]) hk

end

open DisjointCoproductPullback

/-- Over the opposite simplex category the two short sides determine each
triangle. Thus fixing the four restrictions fixes the whole shift witness. -/
private theorem baseTriangle {a b : Δ[2] ⟶ Base.{v}}
    (h₂ : stdSimplex.δ 2 ≫ a = stdSimplex.δ 2 ≫ b)
    (h₀ : stdSimplex.δ 0 ≫ a = stdSimplex.δ 0 ≫ b) : a = b := by
  apply (existsUnique_innerHornFiller_of_iso_nerve
    (nerveOpIso (AsSmall.{v} SimplexCategory)).symm (n := 2) (i := 1)
    (by decide) (by decide) (Λ[2, 1].ι ≫ b)).unique _ rfl
  apply horn₂₁.isPushout.hom_ext
  · simpa only [← Category.assoc, horn.ι_ι] using h₂
  · simpa only [← Category.assoc, horn.ι_ι] using h₀

private theorem baseSquare {a b : Δ[1] ⊗ Δ[1] ⟶ Base.{v}}
    (h₀ : leftSide ≫ a = leftSide ≫ b) (h₁ : rightSide ≫ a = rightSide ≫ b)
    (k₀ : upperSide ≫ a = upperSide ≫ b) (k₁ : bottomSide ≫ a = bottomSide ≫ b) :
    a = b := by
  apply isPushout_squareTriangles.hom_ext
  · apply baseTriangle
    · rw [← Category.assoc, ← Category.assoc, squareTriangle_first_zero, h₀]
    · rw [← Category.assoc, ← Category.assoc, squareTriangle_last_zero, k₁]
  · apply baseTriangle
    · rw [← Category.assoc, ← Category.assoc, squareTriangle_first_one, k₀]
    · rw [← Category.assoc, ← Category.assoc, squareTriangle_last_one, h₁]

private theorem rowOver {M Z : SSet.{v}} {f : M ⟶ Δ[1]} {q : Z ⟶ Base}
    {t : M ⟶ Z} {b : Δ[1] ⟶ Base} (pb : IsPullback t f q b)
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (y : (correspondenceFiber f 1) _⦋0⦌) :
    SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t).edge ≫ q = b := by
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, rightCylinderEdge_yoneda,
    Category.assoc, pb.w, ← Category.assoc, Category.assoc _ hr.choose.hom]
  exact (congrArg (· ≫ b) (hr.choose.edge_over y)).trans (Category.id_comp _)

/-- The comparison in the initial fiber precedes the chosen Cartesian column.
Its triangle lies over the specific degeneracy of that column. -/
private theorem compareColumn {Z C : SSet.{v}} [Z.Quasicategory] [C.Quasicategory]
    {q : Z ⟶ Base} {s : C ⟶ Z} {u : C ⟶ Δ[0]} {b : Δ[1] ⟶ Base}
    (hs : IsPullback s u q (pt 0 ≫ b))
    {x x' : C _⦋0⦌} {z : Z _⦋0⦌}
    (w : HomotopyCategory.mk x ⟶ HomotopyCategory.mk x')
    (j : Edge (s.app (op ⦋0⦌) x') z) (hj : SSet.yonedaEquiv.symm j.edge ≫ q = b) :
    ∃ (a : Edge x x') (l : Edge (s.app (op ⦋0⦌) x) z) (T : Edge.CompStruct (a.map s) j l),
      homMk a = w ∧ SSet.yonedaEquiv.symm T.simplex ≫ q = stdSimplex.σ 0 ≫ b ∧
      SSet.yonedaEquiv.symm l.edge ≫ q = b ∧
      homMk l = (mapHomotopyCategory s).map w ≫ homMk j := by
  obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom w
  obtain ⟨l, hl⟩ := exists_edge_of_homotopyCategory_hom (homMk (a.map s) ≫ homMk j)
  obtain ⟨T⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hl.symm
  have ht : SSet.yonedaEquiv.symm T.simplex ≫ q = stdSimplex.σ 0 ≫ b := by
    apply baseTriangle
    · rw [← Category.assoc, T.δ_two_yonedaEquiv_symm, Edge.map_edge,
        ← SSet.yonedaEquiv_symm_comp, Category.assoc, hs.w, ← Category.assoc _ (stdSimplex.σ _),
        stdSimplex_δ_two_comp_σ_zero, Category.assoc, stdSimplex.δ_one_eq_const,
        ← Category.assoc u (pt 0), pt, SSet.comp_const, ← Category.assoc, SSet.comp_const,
        ← Category.assoc, SSet.comp_const]
    · rw [← Category.assoc, T.δ_zero_yonedaEquiv_symm, hj, ← Category.assoc,
        stdSimplex_δ_zero_comp_σ_zero, Category.id_comp]
  refine ⟨a, l, T, rfl, ht, ?_, ?_⟩
  · rw [← T.δ_one_yonedaEquiv_symm, Category.assoc, ht, ← Category.assoc,
      stdSimplex_δ_one_comp_σ_zero, Category.id_comp]
  · rw [mapHomotopyCategory_map_homMk, hl]

section
variable {M' M Z : SSet.{v}} {q : Z ⟶ Base}
    (P : M' ⟶ M) (f : M ⟶ Δ[1])
    (hf : IsCartesianFibration f) (hf' : IsCartesianFibration (P ≫ f))
    {r : correspondenceFiber f 1 ⟶ correspondenceFiber f 0}
    {r' : correspondenceFiber (P ≫ f) 1 ⟶ correspondenceFiber (P ≫ f) 0}
    (hr : (strictIntervalCorrespondence f).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ f)).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P f i,
      mapHomotopyCategory (correspondenceFiberMap P f i) ⊣ mapHomotopyCategory G)

/-- The four sides are in time-first coordinates. The initial column is the
long edge of the comparison triangle, whose first edge represents w at y. -/
private def LiftedComponent (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{v})
    (s : M' ⟶ Z) (t : M ⟶ Z) (J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z)
    (y : (correspondenceFiber f 1) _⦋0⦌)
    (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
  let x := (a 1).1.app (op ⦋0⦌) y
  let z := r.app (op ⦋0⦌) y
  let i := inc (P ≫ f) 0 ≫ s
  let k := inc f 0 ≫ t
  let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
  ∃ (u : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z))
    (j : Edge (i.app (op ⦋0⦌) ((a 0).1.app (op ⦋0⦌) z)) (k.app (op ⦋0⦌) z))
    (l : Edge (i.app (op ⦋0⦌) (r'.app (op ⦋0⦌) x)) (k.app (op ⦋0⦌) z))
    (T : Edge.CompStruct (u.map i) j l)
    (j' : Edge ((inc (P ≫ f) 1 ≫ s).app (op ⦋0⦌) x) ((inc f 1 ≫ t).app (op ⦋0⦌) y)),
    SSet.yonedaEquiv.symm j.edge = intervalEdge z ≫ J 0 ∧
    SSet.yonedaEquiv.symm j'.edge = intervalEdge y ≫ J 1 ∧
    homMk u = w.app (HomotopyCategory.mk y) ∧
    SSet.yonedaEquiv.symm T.simplex ≫ q = stdSimplex.σ 0 ≫ column e 0 ∧
    IsCartesianEdge q (SSet.yonedaEquiv.symm j.edge) ∧
    IsCartesianEdge q (SSet.yonedaEquiv.symm j'.edge) ∧
    leftSide ≫ L = SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f) hr'.choose x).map s).edge ∧
    rightSide ≫ L = SSet.yonedaEquiv.symm ((rightCylinderEdge f hr.choose y).map t).edge ∧
    upperSide ≫ L = SSet.yonedaEquiv.symm l.edge ∧
    bottomSide ≫ L = SSet.yonedaEquiv.symm j'.edge

private theorem liftByColumns (e : Δ[1] ⟶ Base.{v}) (hq : IsCartesianFibration q)
    {s : M' ⟶ Z} {t : M ⟶ Z}
    (ps : IsPullback s (P ≫ f) q (row e 0)) (pt' : IsPullback t f q (row e 1))
    (H : Δ[1] ⊗ M' ⟶ Z) (h₀ : leftCylinderEndpoint 0 _ ≫ H = s)
    (h₁ : leftCylinderEndpoint 1 _ ≫ H = P ≫ t)
    (J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z)
    (ha : ∀ i, ReadsColumn q (inc (P ≫ f) i ≫ s) (inc f i ≫ t) (column e i)
      (correspondenceFiberMap P f i) (restrictColumn (inc (P ≫ f) i) H) (a i) (J i))
    (y : (correspondenceFiber f 1) _⦋0⦌) :
    ∃ L, L ≫ q = square e ∧ LiftedComponent P f hf hf' hr hr' a q e s t J y L := by
  let : Base.{v}.Quasicategory := @quasicategory_op _
    (inferInstanceAs (nerve (AsSmall.{v} SimplexCategory)).Quasicategory)
  let : InnerFibration q := hq.innerFibration
  let : Z.Quasicategory := quasicategory_of_innerFibration q
  let : InnerFibration (P ≫ f) := hf'.innerFibration
  let : (correspondenceFiber (P ≫ f) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (P ≫ f) (pt 0))
  let x := (a 1).1.app (op ⦋0⦌) y
  let ε : (mapHomotopyCategory (correspondenceFiberMap P f 1)).obj (HomotopyCategory.mk x) ⟶
      HomotopyCategory.mk y := (a 1).2.counit.app (HomotopyCategory.mk y)
  obtain ⟨d, hd, j, ej, hj, cj, hdj⟩ := (ha 0).2.2.2.2 (r'.app (op ⦋0⦌) x) (r.app (op ⦋0⦌) y)
  obtain ⟨d', hd', j', ej', hj', cj', hdj'⟩ := (ha 1).2.2.2.2 x y
  rw [restrictColumn_edge] at hd hd'
  have hε := hdj' ε
  have hid : (a 1).2.homEquiv _ _ ε = 𝟙 ((mapHomotopyCategory (a 1).1).obj
      (HomotopyCategory.mk y)) := by
    rw [Adjunction.homEquiv_apply]
    exact (a 1).2.right_triangle_components (HomotopyCategory.mk y)
  erw [hid, (mapHomotopyCategory (inc (P ≫ f) 1 ≫ s)).map_id, Category.id_comp] at hε
  obtain ⟨m, hm, he⟩ := acrossRow P f hf hf' hr hr' x y ε
  have hsq := alongCylinder H h₀ h₁ (rightCylinderEdge (P ≫ f) hr'.choose x)
    d d' (m.map t) hd hd' (by
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hm, Category.assoc])
  have he' := congrArg ((mapHomotopyCategory t).map) he
  rw [(mapHomotopyCategory t).map_comp, (mapHomotopyCategory t).map_comp,
    mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk] at he'
  have hφ := hdj ((correspondenceMate P f hf hf' hr hr').app (HomotopyCategory.mk x) ≫
    (mapHomotopyCategory r).map ε)
  erw [transpose_app P f hf hf' hr hr' a y] at hφ
  have hp := (IsPullback.of_hasPullback (P ≫ f) (pt 0)).paste_horiz ps
  rw [corner] at hp
  obtain ⟨u, l, T, hu, hT, hl, hcomp⟩ := compareColumn hp
    (x := r'.app (op ⦋0⦌) x)
    ((transportCell P f hf hf' hr hr' (a 0).2 (a 1).2).app (HomotopyCategory.mk y)) j hj
  have comm : homMk l ≫ homMk ((rightCylinderEdge f hr.choose y).map t) =
      homMk ((rightCylinderEdge (P ≫ f) hr'.choose x).map s) ≫ homMk j' := by
    erw [hcomp, ← hφ, Category.assoc, mapHomotopyCategory_comp_map, he',
      ← Category.assoc, hsq, Category.assoc]
    rw [mapHomotopyCategory_comp_map] at hε
    erw [hε]
  obtain ⟨L, hlL, htL, hbL, hrL⟩ := exists_square_of_commuting_edges l
    ((rightCylinderEdge (P ≫ f) hr'.choose x).map s) ((rightCylinderEdge f hr.choose y).map t) j' comm
  refine ⟨L, ?_, u, j, l, T, j', ej, ej', hu, hT, cj, cj', htL, hbL, hlL, hrL⟩
  apply baseSquare
  · rw [← Category.assoc, htL, rowOver ps hr']
    rfl
  · rw [← Category.assoc, hbL, rowOver pt' hr]
    rfl
  · rw [← Category.assoc, hlL, hl]
  · rw [← Category.assoc, hrL, hj']

private def CartesianSides {Z : SSet.{v}} (q : Z ⟶ Base) (L : Δ[1] ⊗ Δ[1] ⟶ Z) : Prop :=
  IsCartesianEdge q (leftSide ≫ L) ∧ IsCartesianEdge q (rightSide ≫ L) ∧
    IsCartesianEdge q (upperSide ≫ L) ∧ IsCartesianEdge q (bottomSide ≫ L)

private theorem componentSides (e : Δ[1] ⟶ Base.{v}) (hq : IsCartesianFibration q)
    {s : M' ⟶ Z} {t : M ⟶ Z}
    (ps : IsPullback s (P ≫ f) q (row e 0)) (pt' : IsPullback t f q (row e 1))
    (hw : IsIso (transportCell P f hf hf' hr hr' (a 0).2 (a 1).2))
    (y : (correspondenceFiber f 1) _⦋0⦌) {L : Δ[1] ⊗ Δ[1] ⟶ Z}
    {J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z}
    (hL : LiftedComponent P f hf hf' hr hr' a q e s t J y L) : CartesianSides q L := by
  let : Base.{v}.Quasicategory := @quasicategory_op _
    (inferInstanceAs (nerve (AsSmall.{v} SimplexCategory)).Quasicategory)
  let : InnerFibration q := hq.innerFibration
  obtain ⟨u, j, l, T, j', _, _, hu, _, cj, cj', ht, hb, hl, hrgt⟩ := hL
  unfold CartesianSides
  rw [ht, hb, hl, hrgt, ← cartesianMorphisms_homMk_iff, ← cartesianMorphisms_homMk_iff,
    ← cartesianMorphisms_homMk_iff]
  refine ⟨rowCart (P ≫ f) hr' hq ps _, rowCart f hr hq pt' _, ?_, cj'⟩
  rw [← HomotopyCategory.homMk_comp_homMk T, ← mapHomotopyCategory_map_homMk, hu]
  exact (cartesianMorphisms_isIso_comp_iff _ _).2 ((cartesianMorphisms_homMk_iff _).2 cj)

end

/-- Evaluate the transport cell on any object of the last fiber, using
the very adjunctions of EtaleTransportSquare. -/
private theorem liftedCell {Z : SSet.{v}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{v})
    (hq : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    ∃ J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z,
    (∀ i, ReadsColumn q (inc (P ≫ f) i ≫ pullback.fst q (row e 0))
      (inc f i ≫ pullback.fst q (row e 1)) (column e i) (correspondenceFiberMap P f i)
      (restrictColumn (inc (P ≫ f) i) H) (a i) (J i)) ∧
    ∀ y : (correspondenceFiber f 1) _⦋0⦌, ∃ L, L ≫ q = square e ∧ CartesianSides q L ∧
      LiftedComponent P f hf hf' (rightTransport f hf).choose_spec
        (rightTransport (P ≫ f) hf').choose_spec a q e
        (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L := by
  intro P f hf hf' a
  have ps : IsPullback (pullback.fst q (row e 0)) (P ≫ f) q (row e 0) := by
    unfold P f
    rw [transport_proj]
    exact IsPullback.of_hasPullback _ _
  have pb := IsPullback.of_hasPullback q (row e 1)
  have ha : ∀ i, ∃ U, ReadsColumn q (inc (P ≫ f) i ≫ pullback.fst q (row e 0))
      (inc f i ≫ pullback.fst q (row e 1)) (column e i) (correspondenceFiberMap P f i)
      (restrictColumn (inc (P ≫ f) i) H) (a i) U := by
    intro i
    unfold a verticalAdjunction
    apply readColumn
  choose J hJ using ha
  refine ⟨J, hJ, ?_⟩
  intro y
  obtain ⟨L, hL, hcomp⟩ := liftByColumns P f hf hf' (rightTransport f hf).choose_spec
    (rightTransport (P ≫ f) hf').choose_spec a e hq.1 ps pb H h₀ (pullback.lift_fst _ _ _).symm J hJ y
  exact ⟨L, hL, componentSides P f hf hf' _ _ a e hq.1 ps pb
    (isIso_transportCell q e hq H h h₀ hc) y hcomp, hcomp⟩

open ProperGeometricMorphisms

/-- One classifier transpose works simultaneously for all shift edges, all
allowed cylinders and every component. It also reads the comparison triangle
over the degeneracy, with the same edge labels as both halves of L. -/
private theorem liftedCellTriangles
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X)) :
    let c := inverseImages X
    ∃ (g : Z ⟶ pullback ambientUniversalProjection.hom c)
      (m : Over.mk (q ≫ c) ⟶ ambientUniversalProjection),
      g ≫ pullback.snd _ c = q ∧ SimplicialMap.IsCategoricalEquivalence g ∧
      m.left = g ≫ pullback.fst _ c ∧
      ∀ (e : Δ[1] ⟶ Base) (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
        (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
        (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)),
        let P := transport q e H h
        let f := pullback.snd q (row e 1)
        let hf : IsCartesianFibration f :=
          isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
        let hf' : IsCartesianFibration (P ≫ f) := by
          unfold P f
          rw [transport_proj]
          exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
        let a := verticalAdjunction q e hq H h h₀ hc
        let R := ReadsTransposedTriangle (q ≫ c) ambientLabel ambientMarkedEvaluation.diagram m
        ∃ J : ∀ i, correspondenceFiber f i ⊗ Δ[1] ⟶ Z,
        (∀ i, ReadsColumn q (inc (P ≫ f) i ≫ pullback.fst q (row e 0))
          (inc f i ≫ pullback.fst q (row e 1)) (column e i) (correspondenceFiberMap P f i)
          (restrictColumn (inc (P ≫ f) i) H) (a i) (J i)) ∧
        ∀ y : (correspondenceFiber f 1) _⦋0⦌, ∃ L, L ≫ q = square e ∧ CartesianSides q L ∧
          LiftedComponent P f hf hf' (rightTransport f hf).choose_spec
            (rightTransport (P ≫ f) hf').choose_spec a q e
            (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L ∧
          R (lowerTriangle ≫ L) ∧ R (upperTriangle ≫ L) ∧
          stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
            stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L ∧
          reverseShift (shiftOpSquare X e) ≫ LTop.ι =
            reverseShift (C := catInfinity.{u + 1})
              (L ≫ q ≫ c ≫ catInfinity.oppositeIso.inv) ∧
          (∀ T : Δ[2] ⟶ Z, T ≫ q = stdSimplex.σ 0 ≫ column e 0 → R T) ∧
          ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
            IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
              (transposedEdge (q ≫ c) ambientLabel ambientMarkedEvaluation.diagram m d)))) := by
  intro c
  obtain ⟨g, m, hg, he, hm, read⟩ := shiftTransposedTriangles X hclass
  refine ⟨g, m, hg, he, hm, ?_⟩
  intro e H h h₀ hc P f hf hf' a R
  obtain ⟨J, hJ, lifts⟩ := liftedCell q e hq H h h₀ hc
  refine ⟨J, hJ, ?_⟩
  intro y
  obtain ⟨L, hL, sides, comp⟩ := lifts y
  obtain ⟨lo, up, diag, rev, iso⟩ := read e L hL
  exact ⟨L, hL, sides, comp, lo, up, diag, rev, fun T _ ↦ transposedTriangle _ _ _ m T, iso⟩

end
end HigherToposTheory.ShiftSection
