module

public import HigherToposTheory.Chapter2.MinimalInnerFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import HigherToposTheory.Chapter2.MinimalModels
import HigherToposTheory.Chapter2.NCategoryCharacterizations
import HigherToposTheory.Chapter2.SimplicialSetInduction

/-!
# Gluing across skeletal cells

The actual skeletal attachment pushout tests extension of a diagram
one simplex at a time. After taking its product with the simplicial
interval, it also glues relative cylinders with fixed lower skeleton.
These are the local-to-global steps needed for the construction in
HTT Proposition 2.3.4.12 (April 2017 edition, printed pp. 110–111).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X := (⊥ : X.Subcomplex).ι

private abbrev Cell (X : SSet.{u}) (d : ℕ) := relativeCellComplexOfMono.Cell (emptyInclusion X) d

private def nondegenerateCell {X : SSet.{u}} {d : ℕ} (x : X.nonDegenerate d) : Cell X d :=
  ⟨x.val, x.prop, by
    rintro ⟨a, _⟩
    exact a.prop⟩

private def absoluteSkeletonIso (X : SSet.{u}) (d : ℕ) :
    (skeletonOfMono (emptyInclusion X) d : SSet.{u}) ≅ X.skeleton d :=
  Subcomplex.eqToIso (skeletonOfMono_bot_ι X d)

private theorem absoluteSkeletonIso_hom_ι (X : SSet.{u}) (d : ℕ) :
    (absoluteSkeletonIso X d).hom ≫ (X.skeleton d).ι =
      (skeletonOfMono (emptyInclusion X) d).ι := by
  rw [absoluteSkeletonIso, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]

private abbrev skeletalStep (X : SSet.{u}) (d : ℕ) :
    (X.skeleton d : SSet.{u}) ⟶ X.skeleton (d + 1) :=
  Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d))

private def attachBoundary (X : SSet.{u}) (d : ℕ) :
    relativeCellComplexOfMono.sigmaBoundary (emptyInclusion X) d ⟶ X.skeleton d :=
  relativeCellComplexOfMono.t (emptyInclusion X) d ≫ (absoluteSkeletonIso X d).hom

private def attachSimplex (X : SSet.{u}) (d : ℕ) :
    relativeCellComplexOfMono.sigmaStdSimplex (emptyInclusion X) d ⟶ X.skeleton (d + 1) :=
  relativeCellComplexOfMono.b (emptyInclusion X) d ≫ (absoluteSkeletonIso X (d + 1)).hom

/-- The boundary of a nondegenerate simplex as attached to the preceding skeleton. -/
def skeletalCellBoundary {X : SSet.{u}} {d : ℕ} (x : X.nonDegenerate d) :
    (∂Δ[d] : SSet.{u}) ⟶ X.skeleton d :=
  (nondegenerateCell x).ιSigmaBoundary ≫ attachBoundary X d

/-- A nondegenerate simplex as a cell of its skeleton. -/
def skeletalCell {X : SSet.{u}} {d : ℕ} (x : X.nonDegenerate d) :
    (Δ[d] : SSet.{u}) ⟶ X.skeleton (d + 1) :=
  (nondegenerateCell x).ιSigmaStdSimplex ≫ attachSimplex X d

/-- The cell map followed by the inclusion into the ambient simplicial set represents
the original nondegenerate simplex. -/
@[reassoc]
theorem skeletalCell_ι {X : SSet.{u}} {d : ℕ} (x : X.nonDegenerate d) :
    skeletalCell x ≫ (X.skeleton (d + 1)).ι = yonedaEquiv.symm x.val := by
  simp only [skeletalCell, attachSimplex, Category.assoc, absoluteSkeletonIso_hom_ι]
  exact (nondegenerateCell x).ι_b_ι

private theorem skeletalCellPushout (X : SSet.{u}) (d : ℕ) :
    IsPushout (attachBoundary X d) (relativeCellComplexOfMono.l (emptyInclusion X) d)
      (skeletalStep X d) (attachSimplex X d) := by
  let i := emptyInclusion X
  let e := absoluteSkeletonIso X d
  let e' := absoluteSkeletonIso X (d + 1)
  refine (relativeCellComplexOfMono.isPushout i d).of_iso'
    (Iso.refl _) e.symm (Iso.refl _) e'.symm ?_ ?_ ?_ ?_
  · change 𝟙 _ ≫ relativeCellComplexOfMono.t i d = (relativeCellComplexOfMono.t i d ≫ e.hom) ≫ e.inv
    rw [Category.id_comp, Category.assoc, e.hom_inv_id, Category.comp_id]
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · apply (cancel_mono (skeletonOfMono i (d + 1)).ι).1
    change (e.inv ≫ relativeCellComplexOfMono.r i d) ≫ (skeletonOfMono i (d + 1)).ι =
      (skeletalStep X d ≫ e'.inv) ≫ (skeletonOfMono i (d + 1)).ι
    have h (k : ℕ) : (absoluteSkeletonIso X k).inv ≫ (skeletonOfMono i k).ι =
        (X.skeleton k).ι := by rw [← absoluteSkeletonIso_hom_ι X k, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, h (d + 1), Subcomplex.homOfLE_ι]
    change e.inv ≫ (skeletonOfMono i d).ι = _
    exact h d
  · change 𝟙 _ ≫ relativeCellComplexOfMono.b i d = (relativeCellComplexOfMono.b i d ≫ e'.hom) ≫ e'.inv
    rw [Category.id_comp, Category.assoc, e'.hom_inv_id, Category.comp_id]

/-- The attached simplex restricts to its attaching map on the boundary. -/
theorem skeletalCell_boundary {X : SSet.{u}} {d : ℕ} (x : X.nonDegenerate d) :
    (boundary d).ι ≫ skeletalCell x =
      skeletalCellBoundary x ≫ Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) := by
  change (boundary d).ι ≫ skeletalCell x = skeletalCellBoundary x ≫ skeletalStep X d
  simp only [skeletalCell, skeletalCellBoundary, Category.assoc]
  rw [← relativeCellComplexOfMono.Cell.ι_l_assoc, ← (skeletalCellPushout X d).w]

private theorem cellBoundary_eq {X : SSet.{u}} {d : ℕ} (c : Cell X d) :
    skeletalCellBoundary (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate d) =
      c.ιSigmaBoundary ≫ attachBoundary X d := by
  have h : nondegenerateCell (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate d) = c := by
    ext
    rfl
  rw [skeletalCellBoundary, h]

private theorem cellSimplex_eq {X : SSet.{u}} {d : ℕ} (c : Cell X d) :
    skeletalCell (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate d) =
      c.ιSigmaStdSimplex ≫ attachSimplex X d := by
  have h : nondegenerateCell (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate d) = c := by
    ext
    rfl
  rw [skeletalCell, h]

/-- Compatible maps on the attached cells and the lower skeleton extend together,
with the prescribed maps recovered on every cell. -/
theorem exists_skeletal_extension_with_cells {X C : SSet.{u}} {d : ℕ}
    (f : (X.skeleton d : SSet.{u}) ⟶ C) (g : ∀ _ : X.nonDegenerate d, (Δ[d] : SSet.{u}) ⟶ C)
    (hg : ∀ x, (boundary d).ι ≫ g x = skeletalCellBoundary x ≫ f) :
    ∃ F : (X.skeleton (d + 1) : SSet.{u}) ⟶ C,
      Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) ≫ F = f ∧
      ∀ x, skeletalCell x ≫ F = g x := by
  let b := Limits.Sigma.desc (fun c : Cell X d ↦ g ⟨c.simplex, c.nonDegenerate⟩)
  have w : attachBoundary X d ≫ f = relativeCellComplexOfMono.l (emptyInclusion X) d ≫ b := by
    ext c : 1
    change c.ιSigmaBoundary ≫ attachBoundary X d ≫ f =
      c.ιSigmaBoundary ≫ relativeCellComplexOfMono.l (emptyInclusion X) d ≫ b
    rw [relativeCellComplexOfMono.Cell.ι_l_assoc, ← Category.assoc c.ιSigmaBoundary,
      ← cellBoundary_eq c, Limits.Sigma.ι_comp_desc]
    exact (hg _).symm
  let P := skeletalCellPushout X d
  refine ⟨P.desc f b w, P.inl_desc _ _ _, fun x ↦ ?_⟩
  rw [skeletalCell, Category.assoc, P.inr_desc, Limits.Sigma.ι_comp_desc]
  rfl

/-- A map on a skeleton extends strictly across the next skeleton exactly when
its restriction to the boundary of each attached simplex extends. -/
theorem exists_skeletal_extension_iff {X C : SSet.{u}} {d : ℕ} (f : (X.skeleton d : SSet.{u}) ⟶ C) :
    (∃ g : (X.skeleton (d + 1) : SSet.{u}) ⟶ C,
      Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) ≫ g = f) ↔
      ∀ x : X.nonDegenerate d, ∃ g : (Δ[d] : SSet.{u}) ⟶ C,
        (boundary d).ι ≫ g = skeletalCellBoundary x ≫ f := by
  constructor
  · rintro ⟨g, hg⟩ x
    exact ⟨skeletalCell x ≫ g, by rw [← Category.assoc, skeletalCell_boundary, Category.assoc, hg]⟩
  · intro h
    classical
    choose g hg using h
    obtain ⟨F, hF, _⟩ := exists_skeletal_extension_with_cells f g hg
    exact ⟨F, hF⟩

/-- For positive cell dimension, a relative homotopy across a skeleton is equivalent to
agreement on the lower skeleton and relative homotopies on the attached cells.
The glued cylinder is constant on the entire lower skeleton, which contains every vertex. -/
theorem isHomotopicRelOver_skeletalStep_iff {X C : SSet.{u}} {d : ℕ} (hd : 0 < d)
    (f g : (X.skeleton (d + 1) : SSet.{u}) ⟶ C) :
    IsHomotopicRelOver (terminal.from C) (Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)))
      (Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) ≫ f) (f ≫ terminal.from C) f g ↔
      (Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) ≫ f =
        Subcomplex.homOfLE (X.skeleton.monotone (Nat.le_succ d)) ≫ g) ∧
      ∀ x : X.nonDegenerate d, IsHomotopicRelOver (terminal.from C) (boundary d).ι
        ((boundary d).ι ≫ skeletalCell x ≫ f) (skeletalCell x ≫ f ≫ terminal.from C)
        (skeletalCell x ≫ f) (skeletalCell x ≫ g) := by
  let r := skeletalStep X d
  change IsHomotopicRelOver (terminal.from C) r (r ≫ f) (f ≫ terminal.from C) f g ↔
    (r ≫ f = r ≫ g) ∧ _
  constructor
  · intro h
    refine ⟨h.restrict_tgt.symm, fun x ↦ ?_⟩
    have hx := h.precomp (skeletalCell x) (skeletalCellBoundary x) (skeletalCell_boundary x)
    rwa [← Category.assoc, ← skeletalCell_boundary, Category.assoc] at hx
  · rintro ⟨hr, hc⟩
    classical
    choose H h₀ h₁ _ hside _ using hc
    let I := (Δ[1] : SSet.{u})
    let A := (X.skeleton d : SSet.{u})
    let b := attachSimplex X d
    let C₀ := Discrete.functor (fun _ : Cell X d ↦ (Δ[d] : SSet.{u}))
    let hSigma := isColimitOfPreserves (tensorRight I)
      (coproductIsCoproduct (fun _ : Cell X d ↦ (Δ[d] : SSet.{u})))
    let chart : Cocone (C₀ ⋙ tensorRight I) :=
      { pt := C
        ι := Discrete.natTrans fun c ↦ H ⟨c.as.simplex, c.as.nonDegenerate⟩ }
    let U := hSigma.desc chart
    have hU (c : Cell X d) :
        (c.ιSigmaStdSimplex ▷ I) ≫ U = H ⟨c.simplex, c.nonDegenerate⟩ :=
      hSigma.fac chart ⟨c⟩
    let V := fst A I ≫ r ≫ f
    have hw : (attachBoundary X d ▷ I) ≫ V =
        (relativeCellComplexOfMono.l (emptyInclusion X) d ▷ I) ≫ U := by
      apply (isColimitOfPreserves (tensorRight I)
        (coproductIsCoproduct (fun _ : Cell X d ↦ (∂Δ[d] : SSet.{u})))).hom_ext
      rintro ⟨c⟩
      change (c.ιSigmaBoundary ▷ I) ≫ (attachBoundary X d ▷ I) ≫ V =
        (c.ιSigmaBoundary ▷ I) ≫ (relativeCellComplexOfMono.l (emptyInclusion X) d ▷ I) ≫ U
      rw [← Category.assoc (c.ιSigmaBoundary ▷ I), ← comp_whiskerRight, ← cellBoundary_eq c,
        ← Category.assoc (c.ιSigmaBoundary ▷ I), ← comp_whiskerRight,
        relativeCellComplexOfMono.Cell.ι_l, comp_whiskerRight, Category.assoc, hU]
      change (skeletalCellBoundary _ ▷ I) ≫ fst A I ≫ r ≫ f = _
      rw [CartesianMonoidalCategory.whiskerRight_fst_assoc, hside]
      have h := congrArg (fun g ↦ fst (∂Δ[d] : SSet.{u}) Δ[1] ≫ g ≫ f)
        (skeletalCell_boundary (⟨c.simplex, c.nonDegenerate⟩ : X.nonDegenerate d)).symm
      simpa only [Category.assoc] using h
    let po := (skeletalCellPushout X d).map (tensorRight I)
    let L := po.desc V U hw
    have hLr : (r ▷ I) ≫ L = V := po.inl_desc _ _ _
    have hLb : (b ▷ I) ≫ L = U := po.inr_desc _ _ _
    have hU₀ : ι₀ ≫ U = b ≫ f := by
      apply Limits.Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ ι₀ ≫ U = c.ιSigmaStdSimplex ≫ b ≫ f
      rw [← ι₀_comp_assoc, hU, h₀, ← Category.assoc c.ιSigmaStdSimplex, ← cellSimplex_eq c]
    have hU₁ : ι₁ ≫ U = b ≫ g := by
      apply Limits.Sigma.hom_ext
      intro c
      change c.ιSigmaStdSimplex ≫ ι₁ ≫ U = c.ιSigmaStdSimplex ≫ b ≫ g
      rw [← ι₁_comp_assoc, hU, h₁, ← Category.assoc c.ιSigmaStdSimplex, ← cellSimplex_eq c]
    refine ⟨L, ?_, ?_, terminal.hom_ext _ _, hLr, fun v ↦ ?_⟩
    · apply (skeletalCellPushout X d).hom_ext
      · change r ≫ ι₀ ≫ L = r ≫ f
        rw [← ι₀_comp_assoc, hLr]
        exact ι₀_fst_assoc _ _
      · change b ≫ ι₀ ≫ L = b ≫ f
        rw [← ι₀_comp_assoc, hLb, hU₀]
    · apply (skeletalCellPushout X d).hom_ext
      · change r ≫ ι₁ ≫ L = r ≫ g
        rw [← ι₁_comp_assoc, hLr]
        exact (ι₁_fst_assoc _ _).trans hr
      · change b ≫ ι₁ ≫ L = b ≫ g
        rw [← ι₁_comp_assoc, hLb, hU₁]
    let v' : A _⦋0⦌ := ⟨v.val, X.mem_skeleton v.val hd⟩
    have hv : r.app (op ⦋0⦌) v' = v := Subtype.ext rfl
    rw [← hv, ← cylinderEdge_whiskerRight, hLr]
    change IsFiberEquivalence _ (cylinderEdge (fst A I ≫ (r ≫ f)) v')
    rw [cylinderEdge_fst]
    exact isFiberEquivalence_σ _ _

end

end HigherToposTheory
