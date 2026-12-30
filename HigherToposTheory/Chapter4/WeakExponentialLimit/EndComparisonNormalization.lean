module

public import HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonDescent
import all HigherToposTheory.Chapter4.WeakExponentialLimit.EndComparisonWalkingArrowSquare

/-!
# Extending normalization along the skeleta

A normalization consists of a homotopy of twisted sections, over a fixed
projection, from a cut-normalized section to the given one. The initial
condition is local on simplices by the single-simplex padding test. Consequently
normalizations over varying simplices of the indexing set form a simplicial
set over the index. Its lifting problems are *relative* normalization problems:
the entire homotopy on the smaller set must be preserved, not only its endpoints.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.WeakExponentialLimit

noncomputable section

local notation "tw" => Functor.whiskerLeft twistedArrowOrdinal.op

variable {A B K C : SSet.{u}} {s : twistedArrow K ⟶ twistedArrow C}

private abbrev universal (d : SimplexCategory) :=
  SSet.yonedaEquiv (𝟙 (stdSimplex.{u}.obj (twistedArrowOrdinal.obj d)))

private theorem tw_eval {d : SimplexCategory} (x : K.obj (op (twistedArrowOrdinal.obj d))) :
    (tw (SSet.yonedaEquiv.symm x)).app (op d) (universal d) = x := by
  change (SSet.yonedaEquiv.symm x).app (op (twistedArrowOrdinal.obj d)) (universal d) = x
  rw [universal, ← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]

/-- Normalization persists after restricting to any indexing simplicial set. -/
theorem CutNormalized.restrict (h : CutNormalized s) (i : A ⟶ K) :
    CutNormalized (tw i ≫ s) := by
  intro m d x j k r hr hk
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ConcreteCategory.comp_apply]
  rw [i.naturality_apply, i.naturality_apply]
  exact h _ j k r hr hk

/-- The normalization test need only be checked over each simplex of the index. -/
theorem cutNormalized_of_simplices
    (h : ∀ {d : SimplexCategory} (x : stdSimplex.obj d ⟶ K), CutNormalized (tw x ≫ s)) :
    CutNormalized s := by
  intro m d x j k r hr hk
  let f := SSet.yonedaEquiv.symm x
  have e := (h f) (d := d) (universal d) j k r hr hk
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, f] at e
  erw [tw_eval x] at e
  erw [f.naturality_apply, f.naturality_apply] at e
  have he : f.app (op (twistedArrowOrdinal.obj d)) (universal d) = x := tw_eval x
  rw [he] at e
  exact e

/-- A deformation over the prescribed projection whose initial section satisfies
all cut equations. The other endpoint is the given section. -/
@[expose] def IsCutNormalization (s : twistedArrow K ⟶ twistedArrow C)
    (H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C) : Prop :=
  ι₁ ≫ H = s ∧ H ≫ twistedArrowProjection C = fst _ _ ≫ s ≫ twistedArrowProjection C ∧
    CutNormalized (ι₀ ≫ H)

theorem IsCutNormalization.restrict {H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C}
    (h : IsCutNormalization s H) (i : A ⟶ K) :
    IsCutNormalization (tw i ≫ s) (tw i ▷ Δ[1] ≫ H) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, ← topNat, Category.assoc, h.1]
  · rw [Category.assoc, h.2.1]
    rfl
  · rw [← Category.assoc, ← bottomNat, Category.assoc]
    exact h.2.2.restrict i

private theorem normalization_of_simplices {H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C}
    (h : ∀ {d : SimplexCategory} (x : stdSimplex.obj d ⟶ K),
      IsCutNormalization (tw x ≫ s) (tw x ▷ Δ[1] ≫ H)) : IsCutNormalization s H := by
  refine ⟨?_, ?_, cutNormalized_of_simplices fun x ↦ ?_⟩
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro x
    have e := (h (SSet.yonedaEquiv.symm x)).1
    rw [← Category.assoc, ← topNat, Category.assoc] at e
    have w := congrArg (fun f ↦ f.app (op d) (universal d)) e
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at w
    erw [tw_eval x] at w
    exact w
  · apply SSet.hom_ext
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    have e := (h (SSet.yonedaEquiv.symm x)).2.1
    rw [Category.assoc, Category.assoc (tw _), ← whiskerRight_fst_assoc] at e
    have w := congrArg (fun f ↦ f.app (op d) (universal d, t)) e
    let y := (tw ((@SSet.yonedaEquiv K (twistedArrowOrdinal.obj d)).symm x)).app (op d) (universal d)
    change (H ≫ twistedArrowProjection C).app (op d) (y, t) =
        (fst _ _ ≫ s ≫ twistedArrowProjection C).app (op d) (y, t) at w
    rw [show y = x from tw_eval x] at w
    exact w
  · rw [← Category.assoc, bottomNat, Category.assoc]
    exact (h x).2.2

/-- Relative normalization with a specified homotopy on the subobject. -/
@[expose] def ExtendsCutNormalizations (i : A ⟶ K) (s : twistedArrow K ⟶ twistedArrow C) : Prop :=
  ∀ H : twistedArrow A ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization (tw i ≫ s) H →
    ∃ G : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C, IsCutNormalization s G ∧ tw i ▷ Δ[1] ≫ G = H

private abbrev NormCell (s : twistedArrow K ⟶ twistedArrow C) (d : SimplexCategory) :=
  { p : (stdSimplex.obj d ⟶ K) × (twistedArrow (stdSimplex.obj d) ⊗ Δ[1] ⟶ twistedArrow C) //
      IsCutNormalization (tw p.1 ≫ s) p.2 }

private def cells (s : twistedArrow K ⟶ twistedArrow C) : SSet.{u} where
  obj d := NormCell s d.unop
  map f := ↾fun p ↦ ⟨(stdSimplex.map f.unop ≫ p.val.1,
    tw (stdSimplex.map f.unop) ▷ Δ[1] ≫ p.val.2), p.property.restrict _⟩
  map_id := by
    rintro ⟨d⟩
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change (stdSimplex.map (𝟙 d) ≫ p.val.1,
      tw (stdSimplex.map (𝟙 d)) ▷ Δ[1] ≫ p.val.2) = p.val
    rw [CategoryTheory.Functor.map_id]
    rfl
  map_comp := by
    rintro ⟨d⟩ ⟨e⟩ ⟨f⟩ i j
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change (stdSimplex.map (j.unop ≫ i.unop) ≫ p.val.1,
      tw (stdSimplex.map (j.unop ≫ i.unop)) ▷ Δ[1] ≫ p.val.2) = _
    rw [stdSimplex.map_comp]
    rfl

private def forgetCell (s : twistedArrow K ⟶ twistedArrow C) : cells s ⟶ K where
  app _ := ↾fun p ↦ SSet.yonedaEquiv p.val.1
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ i
    apply ConcreteCategory.hom_ext
    intro p
    exact (SSet.yonedaEquiv_naturality i.unop p.val.1).symm

private def encode (f : A ⟶ K) (H : twistedArrow A ⊗ Δ[1] ⟶ twistedArrow C)
    (h : IsCutNormalization (tw f ≫ s) H) : A ⟶ cells s where
  app d := ↾fun x ↦ ⟨(SSet.yonedaEquiv.symm x ≫ f,
    tw (SSet.yonedaEquiv.symm x) ▷ Δ[1] ≫ H), h.restrict _⟩
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ i
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext
    change (SSet.yonedaEquiv.symm (A.map i x) ≫ f,
      tw (SSet.yonedaEquiv.symm (A.map i x)) ▷ Δ[1] ≫ H) = _
    have e : SSet.yonedaEquiv.symm (A.map i x) = stdSimplex.map i.unop ≫ SSet.yonedaEquiv.symm x := by
      apply SSet.yonedaEquiv.injective
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      rfl
    rw [e]
    rfl

private theorem encode_base (f : A ⟶ K) (H : twistedArrow A ⊗ Δ[1] ⟶ twistedArrow C)
    (h : IsCutNormalization (tw f ≫ s) H) : encode f H h ≫ forgetCell s = f := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ f) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

private abbrev readCell (g : A ⟶ cells s) {d : SimplexCategory} (x : A.obj (op d)) :=
  (g.app (op d) x).val.2

private theorem readCell_naturality (g : A ⟶ cells s) {d e : SimplexCategory} (i : e ⟶ d)
    (x : A.obj (op d)) : readCell g (A.map i.op x) =
      tw (stdSimplex.map i) ▷ Δ[1] ≫ readCell g x :=
  congrArg (fun p : NormCell s e ↦ p.val.2) (g.naturality_apply i.op x)

private def decode (g : A ⟶ cells s) : twistedArrow A ⊗ Δ[1] ⟶ twistedArrow C where
  app d := ↾fun z ↦ (readCell g (d := twistedArrowOrdinal.obj d.unop) z.1).app d
    (universal d.unop, z.2)
  naturality := by
    rintro ⟨d⟩ ⟨e⟩ i
    apply ConcreteCategory.hom_ext
    rintro ⟨x, t⟩
    let j := twistedArrowOrdinal.map i.unop
    change (readCell g (A.map j.op x)).app (op e) (universal e, (Δ[1] : SSet.{u}).map i t) =
      (twistedArrow C).map i ((readCell g (d := twistedArrowOrdinal.obj d) x).app (op d)
        (universal d, t))
    erw [readCell_naturality, ← NatTrans.naturality_apply]
    have he : (stdSimplex.map j).app (op (twistedArrowOrdinal.obj e)) (universal e) =
        (stdSimplex.obj (twistedArrowOrdinal.obj d)).map j.op (universal d) := by
      rw [universal, universal, ← SSet.yonedaEquiv_comp, SSet.yonedaEquiv_naturality,
        Category.id_comp, Category.comp_id]
    exact congrArg (fun y ↦ (readCell g (d := twistedArrowOrdinal.obj d) x).app (op e)
      (y, (Δ[1] : SSet.{u}).map i t)) he

private theorem decode_restrict (g : A ⟶ cells s) {d : SimplexCategory}
    (x : stdSimplex.obj d ⟶ A) :
    tw x ▷ Δ[1] ≫ decode g = readCell g (SSet.yonedaEquiv x) := by
  apply SSet.hom_ext
  rintro ⟨e⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨y, t⟩
  let j : twistedArrowOrdinal.obj e ⟶ d := stdSimplex.objEquiv y
  change (readCell g (x.app (op (twistedArrowOrdinal.obj e)) y)).app (op e)
    (universal e, t) = _
  have hy : x.app (op (twistedArrowOrdinal.obj e)) y = A.map j.op (SSet.yonedaEquiv x) := by
    simpa only [Equiv.symm_apply_apply] using
      SSet.yonedaEquiv_symm_app (SSet.yonedaEquiv x) y
  rw [hy, readCell_naturality]
  have he : (stdSimplex.map j).app (op (twistedArrowOrdinal.obj e)) (universal e) = y := by
    rw [universal, ← SSet.yonedaEquiv_comp, Category.id_comp]
    apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    exact DFunLike.ext _ _ fun _ ↦ rfl
  exact congrArg (fun z ↦ (readCell g (SSet.yonedaEquiv x)).app (op e) (z, t)) he

private theorem decode_property (g : A ⟶ cells s) :
    IsCutNormalization (tw (g ≫ forgetCell s) ≫ s) (decode g) := by
  apply normalization_of_simplices
  intro d x
  rw [decode_restrict]
  have he : x ≫ g ≫ forgetCell s = (g.app (op d) (SSet.yonedaEquiv x)).val.1 := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp]
    rfl
  change IsCutNormalization (tw (x ≫ g ≫ forgetCell s) ≫ s) _
  rw [he]
  exact (g.app (op d) (SSet.yonedaEquiv x)).property

private theorem decode_comp (g : B ⟶ cells s) (i : A ⟶ B) :
    decode (i ≫ g) = tw i ▷ Δ[1] ≫ decode g := by
  rfl

private theorem decode_encode (f : A ⟶ K) (H : twistedArrow A ⊗ Δ[1] ⟶ twistedArrow C)
    (h : IsCutNormalization (tw f ≫ s) H) : decode (encode f H h) = H := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨x, t⟩
  exact congrArg (fun y ↦ H.app (op d) (y, t)) (tw_eval (K := A) (d := d) x)

private theorem encode_decode (g : A ⟶ cells s) :
    encode (g ≫ forgetCell s) (decode g) (decode_property g) = g := by
  apply SSet.hom_ext
  rintro ⟨d⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply Subtype.ext
  change (SSet.yonedaEquiv.symm x ≫ g ≫ forgetCell s,
    tw (SSet.yonedaEquiv.symm x) ▷ Δ[1] ≫ decode g) = _
  rw [decode_restrict, Equiv.apply_symm_apply]
  refine Prod.ext ?_ rfl
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv (SSet.yonedaEquiv.symm x ≫ g ≫ forgetCell s) = _
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rfl

private theorem lifting_iff (i : A ⟶ B) : HasLiftingProperty i (forgetCell s) ↔
    ∀ f : B ⟶ K, ExtendsCutNormalizations i (tw f ≫ s) := by
  constructor
  · intro h f H hH
    let g := encode (s := s) (i ≫ f) H hH
    have sq : CommSq g i (forgetCell s) f := ⟨encode_base _ _ _⟩
    refine ⟨decode sq.lift, ?_, ?_⟩
    · have e := decode_property sq.lift
      rw [sq.fac_right] at e
      exact e
    · rw [← decode_comp, sq.fac_left]
      exact decode_encode _ _ _
  · intro h
    refine ⟨fun {g f} sq ↦ ?_⟩
    have hg := decode_property g
    rw [sq.w] at hg
    obtain ⟨G, hG, e⟩ := h f (decode g) hg
    let l := encode f G hG
    have hl : l ≫ forgetCell s = f := encode_base _ _ _
    refine CommSq.HasLift.mk' ⟨l, ?_, hl⟩
    have h₁ : (i ≫ l) ≫ forgetCell s = g ≫ forgetCell s := by
      rw [Category.assoc, hl, sq.w]
    have h₂ : decode (i ≫ l) = decode g := by
      rw [decode_comp, show decode l = G from decode_encode _ _ _, e]
    have he := encode_decode (i ≫ l)
    rw [← he, ← encode_decode g]
    congr 1

/-- Relative normalization for arbitrary monomorphisms follows from the
boundary lifting problems over the simplices of the given section's index. -/
theorem extendsCutNormalizations_of_boundary
    (h : ∀ (n : ℕ) (x : Δ[n] ⟶ K), ExtendsCutNormalizations (boundary n).ι (tw x ≫ s))
    (i : A ⟶ K) [Mono i] : ExtendsCutNormalizations i s := by
  have hp : (MorphismProperty.monomorphisms SSet.{u}).rlp (forgetCell s) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact (lifting_iff _).mpr (h n)
  exact (lifting_iff i).mp (hp i (MorphismProperty.monomorphisms.infer_property i)) (𝟙 K)

/-- On a point the given section already satisfies all the cut equations. -/
theorem cutNormalized_stdSimplex_zero (a : twistedArrow (Δ[0] : SSet.{u}) ⟶ twistedArrow C) :
    CutNormalized a := by
  let x := SSet.yonedaEquiv (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}))
  have e {d : SimplexCategory} (y : (twistedArrow (Δ[0] : SSet.{u})).obj (op d)) :
      a.app (op d) y = C.map (twistedCut d).op (a.app (op ⦋0⦌) x) := by
    let p := (SimplexCategory.const d ⦋0⦌ 0).op
    have hy : y = (twistedArrow Δ[0]).map p x := by
      apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext
      exact DFunLike.ext _ _ fun _ ↦ Subsingleton.elim (α := Fin 1) _ _
    rw [hy]
    exact a.naturality_apply p x
  intro m d y j k r _ hk
  rw [e y, e (d := m)]
  conv_lhs => rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp]
  conv_rhs => rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← op_comp, hk]

/-- The empty boundary imposes no compatibility conditions. -/
theorem extendsCutNormalizations_bot (s : twistedArrow K ⟶ twistedArrow C) :
    ExtendsCutNormalizations (⊥ : K.Subcomplex).ι s ↔
      ∃ H, IsCutNormalization s H := by
  constructor
  · intro h
    let t := tw (⊥ : K.Subcomplex).ι ≫ s
    obtain ⟨H, hH, _⟩ := h (fst _ _ ≫ t) (by
      refine ⟨?_, ?_, ?_⟩
      · rw [ι₁_fst_assoc]
      · rw [Category.assoc]
      · intro _ _ x
        exact False.elim x.property)
    exact ⟨H, hH⟩
  · rintro ⟨H, hH⟩ _ _
    refine ⟨H, hH, ?_⟩
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro z
    exact False.elim z.1.property

/-- Only *positive*-dimensional relative problems remain. -/
theorem extendsCutNormalizations_of_boundary_succ
    (h : ∀ (n : ℕ) (x : Δ[n+1] ⟶ K), ExtendsCutNormalizations (boundary (n+1)).ι (tw x ≫ s))
    (i : A ⟶ K) [Mono i] : ExtendsCutNormalizations i s := by
  apply extendsCutNormalizations_of_boundary _ i
  rintro (_ | n) x
  · rw [boundary_zero, extendsCutNormalizations_bot]
    refine ⟨fst _ _ ≫ tw x ≫ s, ?_, ?_, ?_⟩
    · rw [ι₁_fst_assoc]
    · rw [Category.assoc]
    · rw [ι₀_fst_assoc]
      exact cutNormalized_stdSimplex_zero _
  · exact h n x

variable {Z E : K ⟶ C}

/-- Turn the actual relative homotopy into a witness in the canonical
comparison. No choice of a replacement mapping space is involved. -/
theorem exists_comparisonHomotopy_of_isCutNormalization
    (hz : s ≫ twistedArrowSource C = twistedArrowSource K ≫ Z)
    (he : s ≫ twistedArrowTarget C = twistedArrowTarget K ≫ opFunctor.map E)
    {H : twistedArrow K ⊗ Δ[1] ⟶ twistedArrow C} (h : IsCutNormalization s H) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) (mappingEndPoint s hz he)) := by
  have e := congrArg (ι₀ ≫ ·) h.2.1
  rw [ι₀_fst_assoc, ← Category.assoc] at e
  apply (exists_comparisonHomotopy_iff_cutNormalized _).mpr
  refine ⟨ι₀ ≫ H, ?_, ?_, h.2.2, cylinderPoint _ _ hz he H rfl h.1 ?_⟩
  · rw [← twistedArrowProjection_fst, ← Category.assoc, e, Category.assoc,
      twistedArrowProjection_fst, hz]
  · rw [← twistedArrowProjection_snd, ← Category.assoc, e, Category.assoc,
      twistedArrowProjection_snd, he]
  · rw [h.2.1]
    congr 1
    apply Limits.prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst, hz, Limits.prod.lift_fst]
    · rw [Category.assoc, twistedArrowProjection_snd, he, Limits.prod.lift_snd]

/-- Positive-dimensional problems are needed only for sections over pairs
of diagrams, not arbitrary maps between twisted arrows. -/
@[expose] def PositiveCutExtension (C : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (Z E : Δ[n+1] ⟶ C) (a : twistedArrow Δ[n+1] ⟶ twistedArrow C),
    a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z →
    a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E →
    ExtendsCutNormalizations (boundary (n+1)).ι a

/-- It suffices to solve the positive simplex problems for a fixed target.
The index need not be a quasicategory. -/
theorem rightTransformationsToEnd_surjective_of_positiveCutExtension
    (h : PositiveCutExtension C) (p : (Δ[0] : SSet.{u}) ⟶ comparisonEnd Z E) :
    ∃ t : (Δ[0] : SSet.{u}) ⟶ RightTransformations Z E,
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd Z E) p) := by
  obtain ⟨a, hz, he, rfl⟩ := pointLift p
  have hh : ExtendsCutNormalizations (⊥ : K.Subcomplex).ι a := by
    apply extendsCutNormalizations_of_boundary_succ
    intro n x
    apply h n (x ≫ Z) (x ≫ E)
    · rw [Category.assoc, hz, ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext
      intro d
      exact (x.naturality (AugmentedSimplexCategory.inl' d.unop d.unop).op).symm
    · rw [Category.assoc, he, Functor.map_comp, ← Category.assoc, ← Category.assoc]
      congr 1
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro y
      apply opObjEquiv.injective
      exact (x.naturality_apply (AugmentedSimplexCategory.inr' d.unop d.unop).op y).symm
  obtain ⟨_, hn⟩ := (extendsCutNormalizations_bot _).mp hh
  exact exists_comparisonHomotopy_of_isCutNormalization hz he hn

/-- For a single edge we can normalize without prescribing the vertex paths.
This is weaker than the relative lifting property at `n = 0`. -/
theorem exists_isCutNormalization_stdSimplex_one
    {Z E : (Δ[1] : SSet.{u}) ⟶ C} {a : twistedArrow (Δ[1] : SSet.{u}) ⟶ twistedArrow C}
    (hz : a ≫ twistedArrowSource C = twistedArrowSource _ ≫ Z)
    (he : a ≫ twistedArrowTarget C = twistedArrowTarget _ ≫ opFunctor.map E) :
    ∃ H, IsCutNormalization a H := by
  obtain ⟨H, h₀, h₁, hp⟩ := walkingArrowNormalization a hz he
  refine ⟨H, h₁, ?_, ?_⟩
  · rw [hp]
    congr 1
    apply Limits.prod.hom_ext
    · rw [Limits.prod.lift_fst, Category.assoc, twistedArrowProjection_fst, hz]
    · rw [Limits.prod.lift_snd, Category.assoc, twistedArrowProjection_snd, he]
  · rw [h₀]
    exact cutCompatible_iff_cutNormalized.mp (cutCompatible_twistedCylinder (walkingArrowSquare a))

end
end HigherToposTheory.WeakExponentialLimit
