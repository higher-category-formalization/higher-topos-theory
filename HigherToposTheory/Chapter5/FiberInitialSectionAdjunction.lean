module

public import HigherToposTheory.Chapter2.FiberInitialSubcomplex
public import HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import HigherToposTheory.Chapter2.CartesianBoundaryLifting
import LeanFormalizations.Quasicategories.CocartesianInverseEdges

/-!
# The left adjoint section of a Cartesian fibration

[HTT Proposition 5.2.4.3, April 2017, printed pp. 351–352](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=369).
Use the Cartesian interval correspondence of the given projection. The
existing right cylinder is associated to that projection. Precomposing
its cylinder by the section supplies the left cylinder. A first
horn at the cylinder of the given section has a degenerate first edge in
the base. Its final-color label is a boundary in the opposite face, whose
first vertex is initial in its strict fiber.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.CartesianIntervalCorrespondence HigherToposTheory.IntervalCorrespondence
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "I" => (Δ[1] : SSet)
local notation "H₀[" n "]" => Λ[0 + n + 2, 0]

/-! ### The final-color part of the first horn -/

private abbrev firstFace (n : ℕ) : (Δ[0 + n + 1] : SSet.{u}) ⟶ Δ[0 + n + 2] :=
  stdSimplex.δ 0

private abbrev hornInclusion (n : ℕ) : (H₀[n] : SSet.{u}) ⟶ (Δ[0 + n + 2] : SSet.{u}) :=
  (horn _ 0).ι

private theorem firstFace_app (n d : ℕ) (x : (Δ[0 + n + 1] : SSet.{u}) _⦋d⦌) (i : Fin (d + 1)) :
    ((firstFace n).app (op ⦋d⦌) x) i = (x i).succ := by
  rfl

private theorem initialColors {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    (SSet.yonedaEquiv b) 0 = 0 ∧ (SSet.yonedaEquiv b) 1 = 1 := by
  rw [← Category.assoc, LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι] at h
  have hAt (j : Fin 2) := congrArg (fun f : I ⟶ I ↦ SSet.yonedaEquiv f j) h
  have h0 := hAt 0
  have h1 := hAt 1
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map, simplex_app_apply] at h0 h1
  exact ⟨h0, h1⟩

private theorem colored_eq_firstFace {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    colored (Over.mk b) = stdSimplex.face {0}ᶜ := by
  obtain ⟨h₀, h₁⟩ := initialColors b h
  ext ⟨⟨d⟩⟩ x
  change b.app (op ⦋d⦌) x ∈ final.obj (op ⦋d⦌) ↔
    x ∈ (stdSimplex.face {0}ᶜ).obj (op ⦋d⦌)
  rw [stdSimplex.mem_face_iff, stdSimplex.mem_face_iff]
  simp only [simplex_app_apply, Finset.mem_compl, Finset.mem_singleton]
  refine forall_congr' fun j ↦ ?_
  let xj := (show (Δ[0 + n + 2] : SSet.{u}) _⦋d⦌ from x) j
  change SSet.yonedaEquiv b xj = 1 ↔ xj ≠ 0
  constructor
  · intro hColor hx
    rw [hx, h₀] at hColor
    exact Fin.zero_ne_one hColor
  · intro hx
    have hpos : 0 < xj := Fin.pos_iff_ne_zero.mpr hx
    have hle := stdSimplex.monotone_apply (SSet.yonedaEquiv b) (show (1 : Fin (0 + n + 3)) ≤ xj from hpos)
    change (SSet.yonedaEquiv b) 1 ≤ (SSet.yonedaEquiv b) xj at hle
    rw [h₁] at hle
    exact (Fin.le_last _).antisymm hle

private def coloredFaceIso {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    (Δ[0 + n + 1] : SSet.{u}) ≅ (colored (Over.mk b) : SSet.{u}) :=
  (stdSimplex.faceSingletonComplIso 0) ≪≫
    eqToIso (congrArg (fun A : (Δ[0 + n + 2] : SSet.{u}).Subcomplex ↦ (A : SSet.{u}))
      (colored_eq_firstFace b h).symm)

private theorem coloredFaceIso_hom_ι {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    (coloredFaceIso b h).hom ≫ (colored (Over.mk b)).ι = firstFace n := by
  unfold coloredFaceIso
  have hι {X : SSet.{u}} {A B : X.Subcomplex} (e : A = B) :
      (eqToIso (congrArg (fun T : X.Subcomplex ↦ (T : SSet.{u})) e)).hom ≫ B.ι = A.ι := by
    subst B
    simp
  rw [Iso.trans_hom, Category.assoc, hι (colored_eq_firstFace b h).symm, stdSimplex.faceSingletonComplIso_hom_ι]


private def firstFaceBoundaryToHorn (n : ℕ) : (∂Δ[0 + n + 1] : SSet.{u}) ⟶ H₀[n] :=
  Subcomplex.lift ((boundary (0 + n + 1)).ι ≫ firstFace n) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := (mem_boundary_iff_notMem_range x.val).1 x.property
    apply (mem_horn_iff_notMem_range _ _).2
    refine ⟨i.succ, Fin.succ_ne_zero _, ?_⟩
    rintro ⟨j, hj⟩
    change ((firstFace n).app (op ⦋d⦌) x.val) j = i.succ at hj
    rw [firstFace_app] at hj
    exact hi ⟨j, Fin.succ_injective _ hj⟩)

private abbrev firstHornOver {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I) :
    Over.mk (hornInclusion n ≫ b) ⟶ Over.mk b :=
  diagramOver _ b

private def coloredFirstFaceBoundary {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    (∂Δ[0 + n + 1] : SSet.{u}) ⟶ (colored (Over.mk (hornInclusion n ≫ b)) : SSet.{u}) :=
  Subcomplex.lift (firstFaceBoundaryToHorn n) (by
    rintro d _ ⟨x, rfl⟩
    change ((firstFaceBoundaryToHorn n ≫ hornInclusion n ≫ b).app d x) ∈ final.obj d
    simp only [firstFaceBoundaryToHorn, hornInclusion, Subcomplex.lift_ι_assoc]
    rw [Category.assoc, ← coloredFaceIso_hom_ι b h]
    change b.app d (((coloredFaceIso b h).hom ≫ (colored (Over.mk b)).ι).app d x.val) ∈ final.obj d
    exact ((coloredFaceIso b h).hom.app d x.val).property)

private theorem coloredFirstFaceBoundary_comp {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    coloredFirstFaceBoundary b h ≫ coloredMap (firstHornOver b) =
      (boundary (0 + n + 1)).ι ≫ (coloredFaceIso b h).hom := by
  apply (cancel_mono (colored (Over.mk b)).ι).1
  rw [Category.assoc, coloredMap_ι, ← Category.assoc]
  change (coloredFirstFaceBoundary b h ≫ (colored (Over.mk (hornInclusion n ≫ b))).ι) ≫
    hornInclusion n = _
  simp only [coloredFirstFaceBoundary, firstFaceBoundaryToHorn, hornInclusion, Subcomplex.lift_ι,
    Category.assoc, coloredFaceIso_hom_ι]

private theorem coloredFirstFaceBoundary_epi {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    Epi (coloredFirstFaceBoundary b h) := by
  rw [NatTrans.epi_iff_epi_app]
  rintro ⟨⟨d⟩⟩
  rw [CategoryTheory.epi_iff_surjective]
  intro y
  let x := (coloredFaceIso b h).inv.app (op ⦋d⦌)
    ((coloredMap (firstHornOver b)).app (op ⦋d⦌) y)
  have hx : (firstFace n).app (op ⦋d⦌) x = y.val.val := by
    have heq : (coloredFaceIso b h).inv ≫ firstFace n = (colored (Over.mk b)).ι := by
      rw [← coloredFaceIso_hom_ι b h, Iso.inv_hom_id_assoc]
    change ((coloredMap (firstHornOver b) ≫ (coloredFaceIso b h).inv ≫ firstFace n).app
      (op ⦋d⦌) y) = _
    rw [heq, coloredMap_ι]
    rfl
  have hxBoundary : x ∈ (boundary (0 + n + 1)).obj (op ⦋d⦌) := by
    obtain ⟨i, hi, hiRange⟩ := (mem_horn_iff_notMem_range _ _).1 y.val.property
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    apply (mem_boundary_iff_notMem_range _).2
    refine ⟨k, ?_⟩
    rintro ⟨j, hj⟩
    apply hiRange
    refine ⟨j, ?_⟩
    rw [← hx, firstFace_app, hj]
  refine ⟨⟨x, hxBoundary⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact hx


private abbrev firstEdgeOver {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    Over.mk (𝟙 I) ⟶ Over.mk (hornInclusion n ≫ b) :=
  Over.homMk (LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n) h

private def finalVertexInColor :
    (Δ[0] : SSet.{u}) ⟶ (colored (Over.mk (𝟙 I)) : SSet.{u}) :=
  Subcomplex.lift (stdSimplex.δ (0 : Fin 2)) (by
    rintro ⟨⟨d⟩⟩ _ ⟨x, rfl⟩
    change ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) x) ∈ final.obj (op ⦋d⦌)
    rw [stdSimplex.mem_face_iff]
    intro j
    rw [Finset.mem_singleton]
    change ((stdSimplex.δ (0 : Fin 2)).app (op ⦋d⦌) x) j = 1
    rw [stdSimplex.δ_zero_eq_const]
    rfl)

private theorem coloredFirstFaceBoundary_vertex {n : ℕ} (b : (Δ[0 + n + 2] : SSet.{u}) ⟶ I)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I) :
    (SSet.const (boundaryFirstVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
      coloredFirstFaceBoundary b h = finalVertexInColor ≫ coloredMap (firstEdgeOver b h) := by
  apply (cancel_mono (colored (Over.mk (hornInclusion n ≫ b))).ι).1
  apply (cancel_mono (hornInclusion n)).1
  simp only [Category.assoc, coloredMap_ι_assoc]
  change SSet.const (boundaryFirstVertex (0 + n)) ≫
    coloredFirstFaceBoundary b h ≫ (colored (Over.mk (hornInclusion n ≫ b))).ι ≫
    hornInclusion n =
      finalVertexInColor ≫ (colored (Over.mk (𝟙 I))).ι ≫
        LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n
  have hβ : coloredFirstFaceBoundary b h ≫ (colored (Over.mk (hornInclusion n ≫ b))).ι ≫
      hornInclusion n = (boundary (0 + n + 1)).ι ≫ firstFace n := by
    rw [← Category.assoc]
    rfl
  have hfinal : finalVertexInColor ≫ (colored (Over.mk (𝟙 I))).ι = stdSimplex.δ 0 := rfl
  rw [hβ, ← Category.assoc finalVertexInColor, hfinal,
    LeanFormalizations.Quasicategories.firstOuterHornInitialEdge_ι,
    stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.const_comp]
  rfl

/-! ### The coCartesian lift from a fiber-initial vertex -/

private theorem extendBaseAcrossFirstHorn {D : SSet.{u}} [D.Quasicategory]
    {n : ℕ} (f : (H₀[n] : SSet.{u}) ⟶ D) (x : D _⦋0⦌)
    (h : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ f = SSet.const x) :
    ∃ g : (Δ[0 + n + 2] : SSet.{u}) ⟶ D, hornInclusion n ≫ g = f := by
  let p := stdSimplex.isTerminalObj₀.from D
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  have he : HigherToposTheory.IsCocartesianEdge p (SSet.const x) :=
    (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p x)
  let sq : CommSq f (hornInclusion n) p (stdSimplex.isTerminalObj₀.from _) :=
    ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  obtain ⟨l⟩ := ((isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).1 he n sq h).exists_lift
  exact ⟨l.l, l.fac_left⟩

private theorem fiberInitialCrossEdge_isCocartesian {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) (x : X _⦋0⦌)
    (hx : IsFiberInitial p x) :
    HigherToposTheory.IsCocartesianEdge (totalOver p).hom (crossEdgeOver p x).left := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d b sq he
  let a := firstHornOver b
  let f : Over.mk (hornInclusion n ≫ b) ⟶ totalOver p := Over.homMk d sq.w
  have hb : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ hornInclusion n ≫ b = 𝟙 I := by
    rw [← sq.w, ← Category.assoc, he]
    exact Over.w (crossEdgeOver p x)
  let e := firstEdgeOver b hb
  have hEdge : e ≫ f = crossEdgeOver p x := by
    apply Over.OverMorphism.ext
    exact he
  have hBase : LeanFormalizations.Quasicategories.firstOuterHornInitialEdge n ≫ (probeEquiv p _ f).base =
      SSet.const (p.app (op ⦋0⦌) x) := by
    change e.left ≫ (probeEquiv p _ f).base = _
    rw [← probeEquiv_precomp_base, hEdge, crossEdgeOver_base]
  obtain ⟨g, hg⟩ := extendBaseAcrossFirstHorn _ _ hBase
  let γ := coloredFaceIso b hb
  let β := coloredFirstFaceBoundary b hb
  let P := probeEquiv p _ f
  let base := γ.hom ≫ (colored (Over.mk b)).ι ≫ g
  let lab := β ≫ P.label
  let fSq : CommSq lab (boundary (0 + n + 1)).ι p base := ⟨by
    change (β ≫ P.label) ≫ p = _ ≫ γ.hom ≫ (colored (Over.mk b)).ι ≫ g
    rw [Category.assoc, ← P.comm, ← hg]
    change β ≫ (colored _).ι ≫ a.left ≫ g = _
    rw [← coloredMap_ι_assoc, ← Category.assoc, coloredFirstFaceBoundary_comp b hb,
      Category.assoc]⟩
  have hLab : lab.app (op ⦋0⦌) (boundaryFirstVertex (0 + n)) = x := by
    have hPt : (SSet.const (boundaryFirstVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫ lab =
        SSet.const x := by
      dsimp only [lab, P, β]
      rw [← Category.assoc, coloredFirstFaceBoundary_vertex b hb, Category.assoc,
        ← probeEquiv_precomp_label p e f, hEdge, crossEdgeOver_label,
        finalVertexInColor, Subcomplex.lift_ι_assoc, SSet.comp_const]
    exact (by simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hPt)
  let : InnerFibration p := hp.innerFibration
  have hInitial : IsFiberInitial p (lab.app (op ⦋0⦌) (boundaryFirstVertex (0 + n))) := hLab.symm ▸ hx
  obtain ⟨l⟩ := (IsCartesianFibration.hasLift_boundary_of_isInitial_strictFiber hp fSq hInitial).exists_lift
  apply hasLift_of_extendProbe p sq
  let t := (probeEquiv p (Over.mk b)).symm
    ⟨g, γ.inv ≫ l.l, by
      rw [Category.assoc, l.fac_right]
      dsimp only [base]
      rw [Iso.inv_hom_id_assoc]⟩
  have ht := (probeEquiv p (Over.mk b)).apply_symm_apply
    (⟨g, γ.inv ≫ l.l, by
      rw [Category.assoc, l.fac_right]
      dsimp only [base]
      rw [Iso.inv_hom_id_assoc]⟩ : Probe p (Over.mk b))
  refine ⟨t, probeEquiv_ext _ ?_ ?_⟩
  · change (probeEquiv p _ (a ≫ t)).base = P.base
    rw [probeEquiv_precomp_base, ht]
    exact hg
  · change (probeEquiv p _ (a ≫ t)).label = P.label
    rw [probeEquiv_precomp_label, ht]
    let : Epi β := coloredFirstFaceBoundary_epi b hb
    apply (cancel_epi β).1
    rw [← Category.assoc β, coloredFirstFaceBoundary_comp b hb, Category.assoc,
      Iso.hom_inv_id_assoc]
    exact l.fac_left


/-! ### Association of the given section -/

private theorem section_whisker_face {X S : SSet.{u}} (s : S ⟶ X) (i : Fin 2) :
    intervalFace S i ≫ s ▷ I = s ≫ intervalFace X i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [intervalFace]
  · simp [intervalFace]

private theorem section_whisker_edge {X S : SSet.{u}} (s : S ⟶ X) (x : S _⦋0⦌) :
    intervalEdge x ≫ s ▷ I = intervalEdge (s.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [intervalEdge]
  · simp [intervalEdge]

private def sectionCylinder {X S : SSet.{u}} {p : X ⟶ S} (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) :
    (correspondence p).Cylinder (correspondence p).sourceInclusion
      (s ≫ (correspondence p).targetInclusion) where
  hom := (s ▷ I) ≫ (associatedRightCylinder p).hom
  over := by rw [Category.assoc, (associatedRightCylinder p).over, whiskerRight_snd]
  atSource := by
    rw [← Category.assoc, section_whisker_face, Category.assoc, (associatedRightCylinder p).atSource,
      ← Category.assoc, hs, Category.id_comp]
  atTarget := by
    rw [← Category.assoc, section_whisker_face, Category.assoc, (associatedRightCylinder p).atTarget]

/-- A fiber-initial section is associated to the coCartesian structure on
the interval correspondence of the original projection. -/
theorem isAssociatedLeft_of_fiberInitialSection {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (hInitial : ∀ x : S _⦋0⦌, IsFiberInitial p (s.app (op ⦋0⦌) x)) :
    (correspondence p).IsAssociatedLeft s := by
  let : InnerFibration p := hp.innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  refine ⟨sectionCylinder s hs, fun x ↦ ?_⟩
  change HigherToposTheory.IsCocartesianEdge (correspondence p).projection
    (intervalEdge x ≫ (s ▷ I) ≫ (associatedRightCylinder p).hom)
  rw [← Category.assoc (intervalEdge x) (s ▷ I), section_whisker_edge, associatedRightCylinder_edge]
  exact fiberInitialCrossEdge_isCocartesian hp _ (hInitial x)

/-- HTT Proposition 5.2.4.3. A section of a Cartesian fibration that is initial
in each of its strict fibers is left adjoint to the original fibration. -/
theorem isQuasicategoryLeftAdjoint_of_fiberInitialSection {X S : SSet.{u}} [S.Quasicategory]
    {p : X ⟶ S} (hp : IsCartesianFibration p) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S)
    (hInitial : ∀ x : S _⦋0⦌, IsFiberInitial p (s.app (op ⦋0⦌) x)) :
    IsQuasicategoryLeftAdjoint s p := by
  let : InnerFibration p := hp.innerFibration
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  have hl := isAssociatedLeft_of_fiberInitialSection hp s hs hInitial
  let : InnerFibration (correspondence p).projection := innerFibration_totalOver p
  exact ⟨⟨correspondence p, inferInstance, inferInstance, isCartesianFibration_correspondence p,
    isCocartesianFibration_of_associatedLeft _ hl⟩, hl, isAssociatedRight p⟩

end

end HigherToposTheory
