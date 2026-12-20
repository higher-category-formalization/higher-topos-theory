module

public import HigherToposTheory.Chapter1.CubicalBoundaryLifting
public import HigherToposTheory.Chapter1.RealizedPrism
public import HigherToposTheory.Chapter1.RealizedHomotopyExtension
public import Mathlib.Topology.Homotopy.HomotopyGroup
import all HigherToposTheory.Chapter1.CubicalBoundaryLifting
import all HigherToposTheory.Chapter1.RealizedPrism
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# The realized Boolean cube and its coordinate faces

We use the interval coordinates of the actual realization. A coordinate
reset witnesses the reverse inclusion in the range of each face.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet Simplicial Opposite
open scoped unitInterval Topology Classical

universe u

namespace HigherToposTheory.RealizedBooleanCube
noncomputable section

variable {d : ℕ}

private def bit (i : Fin d) (s : Set (ULift.{u} (Fin d))) : Fin 2 :=
  if ULift.up i ∈ s then 1 else 0

private theorem bit_mono (i : Fin d) : Monotone (bit.{u} i) := by
  intro s t h
  by_cases hi : ULift.up i ∈ s
  · simp [bit, hi, h hi]
  · simp [bit, hi]

/-- The simplicial coordinate given by membership of a Boolean vertex. -/
def projection (i : Fin d) : simplicialCube.{u} d ⟶ Δ[1] :=
  nerveMap (Monotone.functor (f := fun s => ULift.up (bit i s))
    (fun _ _ h => bit_mono i h)) ≫ (stdSimplex.isoNerve 1).inv

theorem projection_apply {m : ℕ} (i : Fin d) (x : (simplicialCube.{u} d) _⦋m⦌)
    (j : Fin (m + 1)) :
    (projection i).app _ x j = if ULift.up i ∈ x.obj j then 1 else 0 := by rfl

private def drop (d : ℕ) : simplicialCube.{u} (d + 1) ⟶ simplicialCube d :=
  nerveMap (Monotone.functor (f := fun s => {i | ULift.up i.down.succ ∈ s})
    (fun _ _ h _ ht => h ht))

private def splitCube (d : ℕ) : simplicialCube.{u} (d + 1) ⟶ Δ[1] ⊗ simplicialCube d :=
  lift (projection 0) (drop d)

private theorem split_injective (m : ℕ) :
    Function.Injective ((splitCube.{u} d).app (op ⦋m⦌)) := by
  intro x y h
  apply CategoryTheory.Functor.ext
  case h_map => intro _ _ _; apply Subsingleton.elim
  case h_obj =>
    intro j
    ext k
    obtain ⟨k⟩ := k
    cases k using Fin.cases with
    | zero =>
      have he : (projection 0).app _ x j = (projection 0).app _ y j :=
        congrArg (fun t : (Δ[1] ⊗ simplicialCube.{u} d) _⦋m⦌ => t.1 j) h
      rw [projection_apply, projection_apply] at he
      split at he <;> split at he <;> simp_all
    | succ k =>
      exact iff_of_eq (congrArg (fun t : (Δ[1] ⊗ simplicialCube.{u} d) _⦋m⦌ =>
        ULift.up k ∈ t.2.obj j) h)

private def prepend (a : Fin 2) (s : Set (ULift.{u} (Fin d))) :
    Set (ULift.{u} (Fin (d + 1))) :=
  {k | Fin.cases (motive := fun _ => Prop) (a = 1) (fun i => ULift.up i ∈ s) k.down}

private theorem prepend_mono {a b : Fin 2} {s t : Set (ULift.{u} (Fin d))}
    (hab : a ≤ b) (hst : s ≤ t) : prepend a s ≤ prepend b t := by
  rintro ⟨k⟩ hk
  cases k using Fin.cases with
  | zero =>
    change a = 1 at hk
    change b = 1
    omega
  | succ k => exact hst hk

private theorem split_surjective (m : ℕ) :
    Function.Surjective ((splitCube.{u} d).app (op ⦋m⦌)) := by
  rintro ⟨a, x⟩
  let y : Fin (m + 1) →o Set (ULift.{u} (Fin (d + 1))) :=
    ⟨fun j => prepend (a j) (x.obj j),
      fun _ _ h => prepend_mono ((stdSimplex.objEquiv a).toOrderHom.monotone h)
        (leOfHom (x.map (homOfLE h)))⟩
  refine ⟨y.toFunctor, Prod.ext ?_ ?_⟩
  · change (projection.{u} (0 : Fin (d + 1))).app (op ⦋m⦌) y.toFunctor = a
    ext j : 1
    change (projection.{u} (0 : Fin (d + 1))).app (op ⦋m⦌) y.toFunctor j = a j
    change bit 0 (prepend (a j) (x.obj j)) = a j
    unfold bit
    split
    next h => exact (show a j = 1 from h).symm
    next h =>
      have ha : (a j : Fin 2) ≠ 1 := h
      exact (show ∀ y : Fin 2, y ≠ 1 → 0 = y by decide) _ ha
  · change (drop.{u} d).app (op ⦋m⦌) y.toFunctor = x
    apply CategoryTheory.Functor.ext
    case h_obj => intro j; rfl
    case h_map => intro _ _ _; apply Subsingleton.elim

private instance (d : ℕ) : IsIso (splitCube.{u} d) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨m⟩⟩
  exact (isIso_iff_bijective _).mpr ⟨split_injective m, split_surjective m⟩

private instance : IsIso (simplicialCubeToSimplex.{u} 0) := by
  rw [NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨m⟩⟩
  apply (isIso_iff_bijective _).mpr
  constructor
  · intro x y _
    apply CategoryTheory.Functor.ext
    case h_obj => intro j; exact Subsingleton.elim _ _
    case h_map => intro _ _ _; apply Subsingleton.elim
  · intro x
    refine ⟨(OrderHom.const _ (∅ : Set (ULift.{u} (Fin 0)))).toFunctor, ?_⟩
    ext j : 1
    omega

instance finite (d : ℕ) : (simplicialCube.{u} d).Finite := by
  induction d with
  | zero => exact finite_of_iso (asIso (simplicialCubeToSimplex.{u} 0)).symm
  | succ d ih => exact finite_of_iso (asIso (splitCube.{u} d)).symm

/-- The usual coordinate interval of the standard 1-simplex. -/
def interval : |(Δ[1] : SSet.{u})| ≃ₜ I :=
  (TopCat.homeoOfIso stdSimplex.toTopObjIsoI).trans Homeomorph.ulift

private def coordinates (d : ℕ) : C(|simplicialCube.{u} d|, Fin d → I) :=
  ⟨fun z i => interval (toTop.map (projection i) z),
    continuous_pi fun i => interval.continuous.comp (toTop.map (projection i)).hom.continuous⟩

private def splitRealized (d : ℕ) :
    |simplicialCube.{u} (d + 1)| ≃ (|(Δ[1] : SSet.{u})| × |simplicialCube.{u} d|) :=
  (TopCat.homeoOfIso (toTop.mapIso (asIso (splitCube d)))).toEquiv.trans
    (realizationProductEquiv _ _)

private theorem coordinates_succ (z : |simplicialCube.{u} (d + 1)|) :
    coordinates (d + 1) z =
      Fin.cons (interval (splitRealized d z).1) (coordinates d (splitRealized d z).2) := by
  have h : splitRealized d z =
      (toTop.map (projection (0 : Fin (d + 1))) z, toTop.map (drop d) z) := by
    change realizationProductEquiv _ _ (toTop.map (splitCube d) z) = _
    rw [realizationProductEquiv_apply, ← toTop.map_comp_apply, ← toTop.map_comp_apply,
      splitCube, lift_fst, lift_snd]
  rw [h]
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  rw [Fin.cons_succ]
  change interval (toTop.map (projection j.succ) z) =
    interval (toTop.map (projection j) (toTop.map (drop d) z))
  rw [← toTop.map_comp_apply]
  rfl

private theorem coordinates_bijective (d : ℕ) : Function.Bijective (coordinates.{u} d) := by
  induction d with
  | zero =>
    let e := TopCat.homeoOfIso (toTop.mapIso (asIso (simplicialCubeToSimplex.{u} 0)))
    constructor
    · exact fun _ _ _ => e.injective (Subsingleton.elim _ _)
    · exact fun t => ⟨e.symm (⦋0⦌.toTopHomeo.symm default), funext fun i => i.elim0⟩
  | succ d ih =>
    constructor
    · intro z z' h
      rw [coordinates_succ, coordinates_succ] at h
      apply (splitRealized d).injective
      exact Prod.ext (interval.injective (by simpa only [Fin.cons_zero] using congrFun h 0))
        (ih.1 (by simpa only [Fin.tail_cons] using congrArg Fin.tail h))
    · intro t
      obtain ⟨y, hy⟩ := ih.2 (Fin.tail t)
      refine ⟨(splitRealized d).symm (interval.symm (t 0), y), ?_⟩
      rw [coordinates_succ, Equiv.apply_symm_apply, Homeomorph.apply_symm_apply, hy, Fin.cons_self_tail]

/-- Realize the Boolean cube using its simplicial membership coordinates. -/
def homeo (d : ℕ) : |simplicialCube.{u} d| ≃ₜ (Fin d → I) := by
  letI := compactSpace_realization (simplicialCube.{u} d)
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ (coordinates_bijective d)) (coordinates d).continuous

theorem homeo_apply (z : |simplicialCube.{u} d|) (i : Fin d) :
    homeo d z i = interval (toTop.map (projection i) z) := by rfl

/-- Forget the last coordinate of the simplicial Boolean cube. -/
def init (d : ℕ) : simplicialCube.{u} (d + 1) ⟶ simplicialCube d :=
  nerveMap (Monotone.functor (f := fun s => {i | ULift.up i.down.castSucc ∈ s})
    (fun _ _ h _ ht => h ht))

theorem init_app_mem {q : SimplexCategoryᵒᵖ} (x : (simplicialCube.{u} (d + 1)).obj q)
    (j : Fin (q.unop.len + 1)) (i : Fin d) :
    ULift.up i ∈ ((init d).app q x).obj j ↔ ULift.up i.castSucc ∈ x.obj j :=
  Iff.rfl

/-- The simplicial projection realizes to the projection on the earlier coordinates. -/
theorem homeo_init (x : |simplicialCube.{u} (d + 1)|) :
    homeo d (toTop.map (init d) x) = Fin.init (homeo (d + 1) x) := by
  funext i
  rw [homeo_apply, ← toTop.map_comp_apply]
  change interval (toTop.map (init d ≫ projection i) x) = homeo (d + 1) x i.castSucc
  rw [homeo_apply]
  rfl

/-- The actual lower or upper subcomplex in a specified coordinate. -/
def face (i : Fin d) (b : Bool) : (simplicialCube.{u} d).Subcomplex :=
  if b then simplicialCubeUpperFace i else simplicialCubeLowerFace i

private theorem mem_face {m : ℕ} {x : (simplicialCube.{u} d) _⦋m⦌} (i : Fin d) (b : Bool) :
    x ∈ (face i b).obj _ ↔ ∀ j, ULift.up i ∈ x.obj j ↔ b = true := by
  cases b
  · change ULift.up i ∉ x.obj (Fin.last m) ↔ _
    exact ⟨fun h j => iff_of_false (fun hj => h (leOfHom (x.map (homOfLE (Fin.le_last j))) hj))
      (by decide), fun h hx => Bool.false_ne_true ((h _).mp hx)⟩
  · change ULift.up i ∈ x.obj 0 ↔ _
    exact ⟨fun h j => iff_of_true (leOfHom (x.map (homOfLE (Fin.zero_le j))) h) rfl,
      fun h => (h 0).mpr rfl⟩

private def endpointMap (Y : SSet.{u}) (b : Bool) : Y ⟶ Δ[1] :=
  SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) ≫ RealizedPrism.endpointInclusion b

private theorem interval_endpoint {Y : SSet.{u}} (b : Bool) (t : |Y|) :
    interval (toTop.map (endpointMap Y b) t) = RealizedPrism.endpoint b := by
  exact RealizedPrism.intervalHomeo_endpointMap b t

private theorem face_projection (i : Fin d) (b : Bool) :
    (face.{u} i b).ι ≫ projection i = endpointMap _ b := by
  apply NatTrans.ext
  funext m
  obtain ⟨⟨m⟩⟩ := m
  apply ConcreteCategory.hom_ext
  intro x
  have h := (mem_face i b).mp x.prop
  ext j : 1
  change (projection i).app _ x.val j = (endpointMap _ b).app _ x j
  rw [projection_apply]
  cases b
  · rw [ite_eq_right (fun hi => Bool.false_ne_true ((h j).mp hi))]
    rfl
  · rw [ite_eq_left ((h j).mpr rfl)]
    rfl

private def reset (i : Fin d) (b : Bool) : simplicialCube.{u} d ⟶ simplicialCube d :=
  nerveMap (Monotone.functor
    (f := fun s => {j | if j = ULift.up i then b = true else j ∈ s})
    (by
      intro s t h j hj
      by_cases e : j = ULift.up i
      · simpa only [Set.mem_ofPred_eq, e, ite_true] using hj
      · simp only [Set.mem_ofPred_eq, ite_eq_right e] at hj ⊢
        exact h hj))

private theorem reset_range (i : Fin d) (b : Bool) :
    Subcomplex.range (reset.{u} i b) ≤ face i b := by
  rintro ⟨⟨m⟩⟩ _ ⟨x, rfl⟩
  apply (mem_face i b).mpr
  intro j
  change (if ULift.up i = ULift.up i then b = true else ULift.up i ∈ x.obj j) ↔ _
  rw [ite_eq_left rfl]

private theorem reset_projection {i j : Fin d} (h : j ≠ i) (b : Bool) :
    reset.{u} i b ≫ projection j = projection j := by
  apply NatTrans.ext
  funext m
  obtain ⟨⟨m⟩⟩ := m
  apply ConcreteCategory.hom_ext
  intro x
  ext k : 1
  change bit j {a | if a = ULift.up i then b = true else a ∈ x.obj k} = bit j (x.obj k)
  simp [bit, h]

/-- Characterizes each of the two actual coordinate faces, in both directions. -/
theorem range_face (i : Fin d) (b : Bool) :
    Set.range (toTop.map (face.{u} i b).ι) = {z | homeo d z i = RealizedPrism.endpoint b} := by
  have hf (y : |(face.{u} i b : SSet)|) :
      homeo d (toTop.map (face i b).ι y) i = RealizedPrism.endpoint b := by
    rw [homeo_apply, ← toTop.map_comp_apply, face_projection, interval_endpoint]
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact hf y
  · intro hz
    let r := (face.{u} i b).lift (reset i b) (reset_range i b)
    refine ⟨toTop.map r z, (homeo d).injective ?_⟩
    funext j
    by_cases h : j = i
    · subst j
      exact (hf _).trans (Eq.symm hz)
    · rw [← toTop.map_comp_apply, Subcomplex.lift_ι, homeo_apply,
        ← toTop.map_comp_apply, reset_projection h, homeo_apply]

theorem range_upperFace (i : Fin d) :
    Set.range (toTop.map (simplicialCubeUpperFace.{u} i).ι) = {z | homeo d z i = 1} :=
  range_face i true

theorem range_lowerFace (i : Fin d) :
    Set.range (toTop.map (simplicialCubeLowerFace.{u} i).ι) = {z | homeo d z i = 0} :=
  range_face i false

theorem face_le_boundary (i : Fin d) (b : Bool) :
    face.{u} i b ≤ simplicialCubeBoundary d := by
  cases b
  · exact (le_iSup simplicialCubeLowerFace i).trans le_sup_right
  · exact (le_iSup simplicialCubeUpperFace i).trans le_sup_left

/-- The realization of the union of the coordinate faces is the entire boundary. -/
theorem range_boundary (d : ℕ) :
    Set.range (toTop.map (simplicialCubeBoundary.{u} d).ι) =
      (homeo d) ⁻¹' Cube.boundary (Fin d) := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨m, x, w, rfl⟩ := exists_realizationPoint y
    have hx := x.prop
    change x.val ∈ (⨆ i : Fin d, simplicialCubeUpperFace i).obj _ ∨
      x.val ∈ (⨆ i : Fin d, simplicialCubeLowerFace i).obj _ at hx
    simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨i, b, hb⟩ : ∃ i : Fin d, ∃ b : Bool, x.val ∈ (face i b).obj _ := by
      rcases hx with ⟨i, hi⟩ | ⟨i, hi⟩
      · exact ⟨i, true, hi⟩
      · exact ⟨i, false, hi⟩
    have he : toTop.map (simplicialCubeBoundary d).ι (realizationPoint x w) ∈
        Set.range (toTop.map (face i b).ι) := by
      refine ⟨realizationPoint ⟨x.val, hb⟩ w, ?_⟩
      rw [realizationPoint_naturality, realizationPoint_naturality]
      rfl
    rw [range_face] at he
    refine ⟨i, ?_⟩
    cases b
    · exact Or.inl he
    · exact Or.inr he
  · rintro ⟨i, hi⟩
    obtain ⟨b, hb⟩ : ∃ b : Bool, homeo d z i = RealizedPrism.endpoint b := by
      rcases hi with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    have hf : z ∈ Set.range (toTop.map (face i b).ι) := by rw [range_face]; exact hb
    obtain ⟨y, rfl⟩ := hf
    refine ⟨toTop.map (Subcomplex.homOfLE (face_le_boundary i b)) y, ?_⟩
    rw [← toTop.map_comp_apply, Subcomplex.homOfLE_ι]

/-- Detect distinct points by extending the inclusion into an indiscrete space.
Adding a point makes the target contractible even for an empty subobject. -/
theorem injective_realization {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Function.Injective (toTop.map f) := by
  let : TopologicalSpace (Option |A|) := ⊤
  let Y := TopCat.of (Option |A|)
  have hc : ∃ y : Y, (ContinuousMap.id Y).Homotopic (ContinuousMap.const _ y) := by
    refine ⟨none, ⟨{ toFun := fun p => if p.1 = 0 then p.2 else none
                     continuous_toFun := continuous_top
                     map_zero_left := by intro; simp
                     map_one_left := by intro; simp }⟩⟩
  obtain ⟨g, hg⟩ := extend_into_contractible f Y hc ⟨some, continuous_top⟩
  intro x y he
  apply Option.some.inj
  exact (hg x).symm.trans ((congrArg g he).trans (hg y))

/-- The boundary homeomorphism is the restriction of the actual coordinate map. -/
def boundaryHomeo (d : ℕ) :
    |(simplicialCubeBoundary.{u} d : SSet)| ≃ₜ ↥(Cube.boundary (Fin d)) := by
  let i := (simplicialCubeBoundary.{u} d).ι
  let h := homeo.{u} d
  let f : |(simplicialCubeBoundary.{u} d : SSet)| → ↥(Cube.boundary (Fin d)) :=
    fun y => ⟨h (toTop.map i y), by
      exact (show toTop.map i y ∈ (homeo d) ⁻¹' Cube.boundary (Fin d) by
        rw [← range_boundary]; exact ⟨y, rfl⟩)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun x y he => injective_realization i (h.injective (congrArg Subtype.val he)), ?_⟩
    intro t
    have ht : h.symm t ∈ Set.range (toTop.map (simplicialCubeBoundary d).ι) := by
      rw [range_boundary, Set.mem_preimage]
      exact (show h (h.symm t) ∈ Cube.boundary (Fin d) by rw [h.apply_symm_apply]; exact t.prop)
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, Subtype.ext ((congrArg h hy).trans (h.apply_symm_apply _))⟩
  letI := compactSpace_realization (simplicialCubeBoundary.{u} d : SSet)
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf)
    ((h.continuous.comp (toTop.map i).hom.continuous).subtype_mk _)

theorem boundaryHomeo_apply (y : |(simplicialCubeBoundary.{u} d : SSet)|) :
    (boundaryHomeo d y).val = homeo d (toTop.map (simplicialCubeBoundary d).ι y) := by rfl

end
end HigherToposTheory.RealizedBooleanCube
