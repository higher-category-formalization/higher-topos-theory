module

import HigherToposTheory.Chapter4.WeakExponentialLimit.SymmetricExponentialAdjunction
import HigherToposTheory.Chapter4.WeakExponentialLimit.CylinderPointwiseUnit

/-!
Take minimum in the ordinary nerve of the chain of length four, with fixed
target 1 and the original cocone with base arrow from 0 to 2 and apex 2. The
exponent-slot mate holds for the chosen paired family, and the exponent-slot
route gives the limit on the literal opposite of the moving cocone. The
pointwise unit moves with the object: at 0 it sits at `1^0 = 3`, where the
swapped evaluation `0 × 3 ⟶ 1` is nondegenerate, and at 3 it sits at
`1^3 = 1`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace WeakExponentialExponentMateExamples

noncomputable section

private abbrev A := Fin 4
private abbrev C := nerve A

private def minimum : A × A ⥤ A where
  obj a := min a.1 a.2
  map f := homOfLE (min_le_min (leOfHom f.1) (leOfHom f.2))

private def mul : C ⊗ C ⟶ C :=
  nerveProdComparison A A ≫ nerveMap minimum

private def fixedMinimum (a : A) : A ⥤ A :=
  (show Monotone (fun b : A ↦ min b a) from fun _ _ h ↦ min_le_min h le_rfl).functor

private def implication (a b : A) : A := if a ≤ b then ⊤ else b

private theorem minimum_gc (a : A) : GaloisConnection (fun b : A ↦ min b a) (implication a) := by
  intro b c
  rw [min_le_iff]
  by_cases h : a ≤ c <;> simp [implication, h]

private def rightAdjoint (a : A) : A ⥤ A := (minimum_gc a).monotone_u.functor

private def minimumAdjunction (a : A) : fixedMinimum a ⊣ rightAdjoint a :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun b c ↦
        ⟨fun f ↦ homOfLE ((minimum_gc a b c).1 (leOfHom f)),
          fun f ↦ homOfLE ((minimum_gc a b c).2 (leOfHom f)),
          fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      homEquiv_naturality_left_symm := fun _ _ ↦ Subsingleton.elim _ _
      homEquiv_naturality_right := fun _ _ ↦ Subsingleton.elim _ _ }

private theorem ext_from_vertices {V : SSet.{0}} {f g : V ⟶ C}
    (h : ∀ v : V _⦋0⦌, f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v) : f = g := by
  apply SSet.hom_ext
  rintro ⟨n⟩
  apply ConcreteCategory.hom_ext
  intro s
  apply ComposableArrows.ext _ (fun _ _ ↦ Subsingleton.elim _ _)
  intro k
  have restrict (f : V ⟶ C) :
      (f.app (op n) s).obj k =
        (f.app (op ⦋0⦌) (V.map (SimplexCategory.const ⦋0⦌ n k).op s)).obj 0 := by
    have hf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ n k).op) s
    exact (congrArg (fun v : ComposableArrows A 0 ↦ v.obj 0) hf).symm
  rw [restrict f, restrict g, h]

set_option backward.isDefEq.respectTransparency false in
private theorem mul_vertex (a b : C _⦋0⦌) :
    nerveEquiv (mul.app (op ⦋0⦌) (a, b)) = min (nerveEquiv a) (nerveEquiv b) := by
  simp only [mul, NatTrans.comp_app, ConcreteCategory.comp_apply, nerveProdComparison_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem fixedMinimum_nerve (y : C _⦋0⦌) :
    lift (𝟙 C) (SSet.const y) ≫ mul = nerveMap (fixedMinimum (nerveEquiv y)) := by
  apply ext_from_vertices
  intro z
  have h : (lift (𝟙 C) (SSet.const y)).app (op ⦋0⦌) z = (z, y) := by
    apply Prod.ext
    · change ((lift (𝟙 C) (SSet.const y) ≫ fst C C).app (op ⦋0⦌) z) = z
      rw [lift_fst]
      rfl
    · have hc := SSet.yonedaEquiv_comp (SSet.const z : Δ[0] ⟶ C) (SSet.const y : C ⟶ C)
      rw [SSet.comp_const, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hc
      change ((lift (𝟙 C) (SSet.const y) ≫ snd C C).app (op ⦋0⦌) z) = y
      rw [lift_snd]
      exact hc.symm
  apply nerveEquiv.injective
  change nerveEquiv (mul.app (op ⦋0⦌) ((lift (𝟙 C) (SSet.const y)).app (op ⦋0⦌) z)) = _
  rw [h, mul_vertex]
  rfl

private def chosen : ProductAdjointFamily mul :=
  (exists_productAdjointFamily mul (fun y ↦ by
    rw [fixedMinimum_nerve]
    exact ⟨nerveMap (rightAdjoint (nerveEquiv y)),
      isQuasicategoryLeftAdjoint_nerve_poset (minimumAdjunction (nerveEquiv y))⟩)).some

private def interchange : CartesianProductInterchange mul where
  hom := fst (C ⊗ C) coherentIso ≫ mul
  source := by simp
  target := by
    simp only [lift_fst_assoc, Category.id_comp]
    apply ext_from_vertices
    rintro ⟨y, z⟩
    have hb : (β_ C C).hom.app (op ⦋0⦌) (y, z) = (z, y) := by
      apply Prod.ext
      · exact congrArg (fun (f : C ⊗ C ⟶ C) ↦ f.app (op ⦋0⦌) (y, z)) (braiding_hom_fst C C)
      · exact congrArg (fun (f : C ⊗ C ⟶ C) ↦ f.app (op ⦋0⦌) (y, z)) (braiding_hom_snd C C)
    apply nerveEquiv.injective
    change nerveEquiv (mul.app (op ⦋0⦌) (y, z)) =
      nerveEquiv (mul.app (op ⦋0⦌) ((β_ C C).hom.app (op ⦋0⦌) (y, z)))
    rw [hb, mul_vertex, mul_vertex, min_comm]

private def point (a : A) : C _⦋0⦌ := nerveEquiv.symm a

private def shape : Fin 2 ⥤ A :=
  (show Monotone (fun a : Fin 2 ↦ if a = 0 then (0 : A) else 2) from by decide).functor

private def originalCocone : Cocone shape where
  pt := 2
  ι :=
    { app := fun a ↦ homOfLE (by change (if a = 0 then (0 : A) else 2) ≤ 2; split <;> decide)
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def originalCocone_isColimit : IsColimit originalCocone where
  desc s := s.ι.app 1
  fac _ _ := Subsingleton.elim _ _
  uniq _ _ _ := Subsingleton.elim _ _

private def originalDiagram := nerveCoconeDiagram originalCocone

private instance : C.op.Quasicategory := HigherToposTheory.quasicategory_op

private theorem symmetric (y z : C _⦋0⦌) : mul.app (op ⦋0⦌) (y, z) = mul.app (op ⦋0⦌) (z, y) := by
  apply nerveEquiv.injective
  rw [mul_vertex, mul_vertex, min_comm]

/-- Apply the general exponent-slot mate to the chosen family at the fixed target. -/
private theorem movingMate : chosen.ExponentMate (point 1) := chosen.exponentMate _

/-- The exponent-slot route gives the limit on the literal opposite of the
original moving cocone. -/
example : IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ chosen.exponential (point 1)) :=
  chosen.isLimitDiagram_oppositeCocone_of_exponentMate (point 1) movingMate
    (chosen.exists_rightAdjoint_leftMultiplication_poset symmetric) originalDiagram
    ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩)

/-- The interchange of factors transports the chosen right adjoints of `- × a`
to right adjoints of `a × -`, without the poset argument. -/
example (a : C _⦋0⦌) : ∃ g : C ⟶ C, IsQuasicategoryLeftAdjoint (leftMultiplication mul a) g :=
  chosen.exists_rightAdjoint_leftMultiplication interchange a

/-- Neither the mate nor the transported adjunction needs thinness here. -/
private theorem movingLimit :
    IsLimitDiagram (oppositeCoconeDiagram originalDiagram ≫ chosen.exponential (point 1)) :=
  chosen.isLimitDiagram_oppositeCocone_of_exponentMate_of_interchange interchange (point 1)
    movingMate originalDiagram
    ((isColimitDiagram_nerveCoconeDiagram_iff originalCocone).2 ⟨originalCocone_isColimit⟩)

private theorem edge_iff (a b : A) : Nonempty (C.Edge (point a) (point b)) ↔ a ≤ b := by
  refine nerve.homEquiv.nonempty_congr.trans ?_
  simp only [point, Equiv.apply_symm_apply]
  exact ⟨fun ⟨f⟩ ↦ leOfHom f, fun h ↦ ⟨homOfLE h⟩⟩

private theorem mul_point (a b : A) : mul.app (op ⦋0⦌) (point a, point b) = point (min a b) := by
  apply nerveEquiv.injective
  rw [mul_vertex]
  simp [point]

private theorem exponential_edge_iff (a b : A) :
    Nonempty (C.Edge (point a)
      ((chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point b)))) ↔
      min a b ≤ 1 := by
  rw [← chosen.nonemptyEdge_iff, mul_point, edge_iff]

private theorem point_nerveEquiv (v : C _⦋0⦌) : point (nerveEquiv v) = v :=
  Equiv.symm_apply_apply _ _

private theorem isPointwiseUnit_iff {a : A} {y : C.op _⦋0⦌}
    (e : C.Edge (point a) ((chosen.exponential (point 1)).app (op ⦋0⦌) y)) :
    IsPointwiseUnit (chosen.exponential (point 1)) e ↔
      ∀ b : A, min a b ≤ 1 → b ≤ nerveEquiv (opObjEquiv y) := by
  rw [isPointwiseUnit_iff_of_thin (nerveOpIso A).inv (opFunctorCompOpFunctorIso.hom.app C)]
  constructor
  · intro h b hb
    have hz := h (opObjEquiv.symm (point b)) ((exponential_edge_iff a b).2 hb)
    rw [show y = opObjEquiv.symm (point (nerveEquiv (opObjEquiv y))) by
      rw [point_nerveEquiv]; rfl, nonempty_opEdge_iff, edge_iff] at hz
    exact hz
  · intro h z hz
    obtain ⟨b, rfl⟩ := (opObjEquiv.trans nerveEquiv).symm.surjective z
    change Nonempty (C.Edge (point a) ((chosen.exponential (point 1)).app (op ⦋0⦌)
      (opObjEquiv.symm (point b)))) at hz
    change Nonempty (C.op.Edge y (opObjEquiv.symm (point b)))
    rw [show y = opObjEquiv.symm (point (nerveEquiv (opObjEquiv y))) by
      rw [point_nerveEquiv]; rfl, nonempty_opEdge_iff, edge_iff]
    exact h b ((exponential_edge_iff a b).1 hz)

/-- Every pointwise unit at 0 sits at `1^0 = 3`. -/
example (y : C.op _⦋0⦌) (e : C.Edge (point 0) ((chosen.exponential (point 1)).app (op ⦋0⦌) y))
    (he : IsPointwiseUnit (chosen.exponential (point 1)) e) : opObjEquiv y = point 3 := by
  have h : nerveEquiv (opObjEquiv y) = 3 :=
    le_antisymm (Fin.le_last _) ((isPointwiseUnit_iff e).1 he 3 (by decide))
  rw [← point_nerveEquiv (opObjEquiv y), h]

/-- Every pointwise unit at 3 sits at `1^3 = 1`. -/
example (y : C.op _⦋0⦌) (e : C.Edge (point 3) ((chosen.exponential (point 1)).app (op ⦋0⦌) y))
    (he : IsPointwiseUnit (chosen.exponential (point 1)) e) : opObjEquiv y = point 1 := by
  have h₁ := (isPointwiseUnit_iff e).1 he 1 (by decide)
  have he' : Nonempty (C.Edge (point 3) ((chosen.exponential (point 1)).app (op ⦋0⦌)
      (opObjEquiv.symm (point (nerveEquiv (opObjEquiv y)))))) := by
    rw [point_nerveEquiv]
    exact ⟨e⟩
  have h₂ := (exponential_edge_iff 3 _).1 he'
  have hb : nerveEquiv (opObjEquiv y) ≤ 3 := Fin.le_last _
  rw [min_eq_right hb] at h₂
  rw [← point_nerveEquiv (opObjEquiv y), le_antisymm h₂ h₁]

/-- The swapped evaluation `0 × 3 ⟶ 1` at `3 = 1^0`, nondegenerate. -/
private def swappedEvaluation : C.Edge (mul.app (op ⦋0⦌) (point 0, point 3)) (point 1) :=
  let f : C.Edge (point 0) (point 1) := nerve.homEquiv.symm (homOfLE (by decide))
  f.ofEq ((mul_point 0 3).trans (congrArg point (by decide))).symm rfl

/-- The swapped evaluation is a pointwise counit for multiplication by 0, and
the general mate turns its transpose `0 ⟶ 1^3` into a pointwise unit. -/
private theorem movingTransposeUnit : ∃ e : C.Edge (point 0)
      ((chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 3))),
    chosen.Transposes (point 1) (point 3) (point 0) swappedEvaluation.edge e.edge ∧
      IsPointwiseUnit (chosen.exponential (point 1)) e := by
  obtain ⟨e, he⟩ := chosen.exists_transposes (point 1) (point 3) (point 0) swappedEvaluation
  refine ⟨e, he, movingMate (point 0) (opObjEquiv.symm (point 3))
    (opEdge (swappedEvaluation.ofEq (leftMultiplication_app mul (point 0) (point 3)).symm rfl))
    e he ?_⟩
  let j := opFunctorCompOpFunctorIso.hom.app C
  refine (isPointwiseUnit_iff_of_thin j j _ _).2 fun z _ ↦ ?_
  obtain ⟨b, rfl⟩ := (opObjEquiv.trans nerveEquiv).symm.surjective z
  change Nonempty (C.op.Edge (opObjEquiv.symm (point 3)) (opObjEquiv.symm (point b)))
  rw [nonempty_opEdge_iff, edge_iff]
  exact Fin.le_last _

section Squares

open HigherToposTheory.AdjointFunctorCategories HigherToposTheory.IntervalCorrespondence

private def rise : C.Edge (point 0) (point 3) := nerve.homEquiv.symm (homOfLE (by decide))

private def movingArrow : C ⊗ Δ[1] ⟶ C := snd _ _ ≫ SSet.yonedaEquiv.symm rise.edge

private theorem moving_start : intervalFace C 0 ≫ movingArrow = SSet.const (point 0) := by
  rw [movingArrow, intervalFace, lift_snd_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from C), Category.assoc,
    ← stdSimplex.δ_one_eq_const, rise.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

private theorem moving_end : intervalFace C 1 ≫ movingArrow = SSet.const (point 3) := by
  rw [movingArrow, intervalFace, lift_snd_assoc,
    ← SSet.comp_const (stdSimplex.isTerminalObj₀.from C), Category.assoc,
    ← stdSimplex.δ_zero_eq_const, rise.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
    SSet.comp_const]

/-- Over `0 ⟶ 3`, the second unit square at `0` fits the evaluation
square for `0 × 3 ⟶ 1` along their entire common face. -/
example : intervalFace (T C ⊗ Δ[1]) 1 ≫
      chosen.exponentSquare movingArrow fromSecondIdentity (point 0) =
    intervalFace (T C ⊗ Δ[1]) 0 ≫ chosen.evaluationSquare movingArrow swappedEvaluation := by
  rw [chosen.exponentSquare_second_target movingArrow _ moving_end,
    chosen.evaluationSquare_source]

/-- The terminal face of that evaluation square is not stationary:
its endpoints are `1^3` and `1^0`, separated by testing maps from `3`. -/
example : let H := intervalFace (T C ⊗ Δ[1]) 1 ≫
      chosen.evaluationSquare movingArrow swappedEvaluation
    intervalFace (T C) 0 ≫ H ≠ intervalFace (T C) 1 ≫ H := by
  dsimp only
  rw [chosen.evaluationSquare_target]
  have h₀ : intervalFace (T C) 0 ≫ (src C ▷ Δ[1]) ≫ reversedArrow movingArrow =
      SSet.const (opObjEquiv.symm (point 3)) := by
    exact reversedArrow_start movingArrow moving_end
  have h₁ : intervalFace (T C) 1 ≫ (src C ▷ Δ[1]) ≫ reversedArrow movingArrow =
      SSet.const (opObjEquiv.symm (point 0)) := by
    exact reversedArrow_end movingArrow moving_start
  rw [← Category.assoc (src C ▷ _), ← Category.assoc, h₀, ← Category.assoc, h₁,
    SSet.const_comp, SSet.const_comp]
  intro he
  have e := congrArg (fun k : T C ⟶ C ↦ SSet.yonedaEquiv
    (twistedPoint ≫ Tmap (SSet.const (point 0)) ≫ k)) he
  simp only [SSet.comp_const, SSet.yonedaEquiv_const] at e
  have h := (exponential_edge_iff 3 0).2 (by decide)
  rw [← e, exponential_edge_iff] at h
  exact (by decide : ¬ min (3 : A) 3 ≤ 1) h

open SSet.HomotopyCategory (homMk) in
/-- Paste the two units and the nondegenerate evaluation over `0 ⟶ 3`.
The final factor on the right is the moving `1^3 ⟶ 1^0` above. -/
example : ∃ e : C.Edge (point 0)
      ((chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 3))),
    chosen.Transposes (point 1) (point 3) (point 0) swappedEvaluation.edge e.edge ∧
    homMk ((chosen.pairedUnitEdge (point 0) (point 0)).map (constantDiagrams (T C) C)) ≫
        homMk (chosen.productAction movingArrow moving_start moving_end (point 0)) ≫
        homMk ((swappedEvaluation.map (chosen.rightAtVertex (point 0))).map
          (constantDiagrams (T C) C)) =
      homMk ((e.ofEq rfl (chosen.exponential_app_vertex (point 1) (point 3))).map
        (constantDiagrams (T C) C)) ≫
        homMk (chosen.exponentAction movingArrow moving_start moving_end (point 1)) := by
  obtain ⟨e, he⟩ := chosen.exists_transposes (point 1) (point 3) (point 0) swappedEvaluation
  exact ⟨e, he, chosen.transpose_diagonals movingArrow moving_start moving_end (point 0)
    swappedEvaluation e he⟩

local notation "prism(" p ")" =>
  Iso.hom (β_ _ Δ[1]) ≫ Subtype.val (cylinderMappingFiberHomEquiv _ _ p)

/-- The cylinder for `0 ⟶ 1^0` is nonstationary. Its pullback along `tgt`
is the very same long side as for the composite `0 ⟶ 1^3 ⟶ 1^0` along `src`. -/
example : ∃ (e : C.Edge (point 0)
      ((chosen.exponential (point 1)).app (op ⦋0⦌) (opObjEquiv.symm (point 3))))
    (p : C ⟶ cylinderMappingFiber (mul.app (op ⦋0⦌) (point 0, point 0)) (point 1))
    (q : C ⟶ cylinderMappingFiber (point 0)
      ((chosen.rightAtVertex (point 0)).app (op ⦋0⦌) (point 1))),
    chosen.Transposes (point 1) (point 3) (point 0) swappedEvaluation.edge e.edge ∧
    ComposesOver (movingArrow ≫ leftMultiplication mul (point 0))
      (snd C Δ[1] ≫ SSet.yonedaEquiv.symm swappedEvaluation.edge) (prism(p)) ∧
    ComposesOver (snd C Δ[1] ≫ SSet.yonedaEquiv.symm
      (chosen.pairedUnitEdge (point 0) (point 0)).edge)
      ((prism(p)) ≫ chosen.rightAtVertex (point 0)) (prism(q)) ∧
    ComposesOver (snd (T C) Δ[1] ≫ SSet.yonedaEquiv.symm e.edge)
      ((src C ▷ Δ[1]) ≫ reversedArrow movingArrow ≫ chosen.exponential (point 1))
      (prism(tgt C ≫ q)) ∧
    SSet.ι₀ ≫ (prism(q)) ≠ SSet.ι₁ ≫ (prism(q)) := by
  obtain ⟨e, he⟩ := chosen.exists_transposes (point 1) (point 3) (point 0) swappedEvaluation
  obtain ⟨p, q, hp, hq, ht⟩ := chosen.exists_transpose_cylinders movingArrow moving_start
    moving_end (point 0) swappedEvaluation e he
  refine ⟨e, p, q, he, hp, hq, ht, ?_⟩
  rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint,
    (cylinderMappingFiberHomEquiv _ _ q).property.1, ← Category.assoc,
    ι₁_braiding_eq_leftCylinderEndpoint, (cylinderMappingFiberHomEquiv _ _ q).property.2]
  intro eq
  have h := congrArg (fun k : C ⟶ C ↦
    SSet.yonedaEquiv ((SSet.const (point 0) : Δ[0] ⟶ C) ≫ k)) eq
  simp only [SSet.comp_const, SSet.yonedaEquiv_const] at h
  have t := (exponential_edge_iff 3 0).2 (by decide)
  rw [chosen.exponential_app_vertex, ← h, edge_iff] at t
  exact (by decide : ¬ (3 : A) ≤ 0) t

/-- The chosen right-space composite for `0 ⟶ 1 ⟶ 3`, and its Kan
comparison with the long side of the cylinder triangle. -/
private theorem movingPostcomposition :
    let e : C.Edge (point 1) (point 3) := nerve.homEquiv.symm (homOfLE (by decide))
    let p := rightMappingSpaceToCylinderFiber (point 0) (point 1)
    let q := rightMappingSpacePostcompose (point 0) e ≫
      rightMappingSpaceToCylinderFiber (point 0) (point 3)
    ComposesOver (prism(p)) (snd _ Δ[1] ≫ SSet.yonedaEquiv.symm e.edge) (prism(q)) ∧
    (IsIso (toKanHomotopyCategory.map q) ↔ IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (𝟙 C) (point 0) (point 1) ≫
        rightMappingSpacePostcompose (point 0) e))) := by
  intro e p q
  have h := rightMappingSpacePostcompose_composesOver (point 0) e
  refine ⟨h, ComposesOver.postcompose_iso_iff (𝟙 C) e p q ?_ (by rw [Category.comp_id]; exact h)⟩
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (point 0) (point 1)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (cylinderMappingFiber (point 0) (point 1)).KanComplex := cylinderMappingFiber_kanComplex _ _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan p).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber _ _)

end Squares

end

end WeakExponentialExponentMateExamples
