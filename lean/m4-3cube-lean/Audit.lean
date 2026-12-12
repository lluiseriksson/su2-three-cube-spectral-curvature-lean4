module
import ThreeCube

/- Axiom dependencies of every named theorem in the project. -/

-- ThreeCube.Basic
#print axioms ThreeCube.unit_sq
#print axioms ThreeCube.re_cyc
#print axioms ThreeCube.sq_sub
#print axioms ThreeCube.tri_unit
#print axioms ThreeCube.tri_expand
#print axioms ThreeCube.chord
#print axioms ThreeCube.cost_nonneg
#print axioms ThreeCube.cost_comm
#print axioms ThreeCube.p1_star
#print axioms ThreeCube.Hex.rot_three
#print axioms ThreeCube.Hex.W_split
#print axioms ThreeCube.Hex.W_unit
#print axioms ThreeCube.Hex.W_rot
#print axioms ThreeCube.Hex.R_rot
#print axioms ThreeCube.Hex.Q_nonneg
#print axioms ThreeCube.Hex.N0_sq
#print axioms ThreeCube.Hex.N1_sq
#print axioms ThreeCube.Hex.N2_sq
#print axioms ThreeCube.Hex.face_sum
#print axioms ThreeCube.Hex.Sf_nonneg
#print axioms ThreeCube.Hex.p1

-- ThreeCube.Identities
#print axioms ThreeCube.unit_inner
#print axioms ThreeCube.tri_inner
#print axioms ThreeCube.strip_right
#print axioms ThreeCube.strip_left
#print axioms ThreeCube.tri_first
#print axioms ThreeCube.tri_last
#print axioms ThreeCube.tri_rev
#print axioms ThreeCube.tri_turn
#print axioms ThreeCube.tri_strip_end
#print axioms ThreeCube.tri_strip_start
#print axioms ThreeCube.Hex.D_factor
#print axioms ThreeCube.Hex.E_factor
#print axioms ThreeCube.Hex.R_cubic
#print axioms ThreeCube.Hex.W_other
#print axioms ThreeCube.Hex.delta_expand
#print axioms ThreeCube.Hex.D_dot
#print axioms ThreeCube.Hex.E_dot

-- ThreeCube.Key
#print axioms ThreeCube.cross
#print axioms ThreeCube.composition
#print axioms ThreeCube.Hex.DE_norm
#print axioms ThreeCube.Hex.AB_norm
#print axioms ThreeCube.Hex.split_R
#print axioms ThreeCube.Hex.product_nonneg
#print axioms ThreeCube.Hex.pair_bound
#print axioms ThreeCube.Hex.good_delta
#print axioms ThreeCube.Hex.product_rot
#print axioms ThreeCube.Hex.key_lemma

-- ThreeCube.Bounds
#print axioms ThreeCube.amgm3
#print axioms ThreeCube.curve_formula
#print axioms ThreeCube.curve_param
#print axioms ThreeCube.bound_polynomial
#print axioms ThreeCube.global_bounds
#print axioms ThreeCube.re_lower
#print axioms ThreeCube.cost_upper
#print axioms ThreeCube.Hex.Sh_cap
#print axioms ThreeCube.Hex.product_amgm
#print axioms ThreeCube.Hex.p2
#print axioms ThreeCube.Hex.p2_sharp
#print axioms ThreeCube.Hex.p2_polynomial
#print axioms ThreeCube.Hex.p2_global

-- ThreeCube.Family
#print axioms ThreeCube.re_double
#print axioms ThreeCube.Frame.unit_x
#print axioms ThreeCube.Frame.unit_y
#print axioms ThreeCube.Frame.unit_z
#print axioms ThreeCube.Frame.triple_re
#print axioms ThreeCube.Frame.hex_re
#print axioms ThreeCube.Frame.uniform
#print axioms ThreeCube.Frame.actions
#print axioms ThreeCube.p3
#print axioms ThreeCube.p3_attains
#print axioms ThreeCube.Hex.equality
#print axioms ThreeCube.p3_saturates
#print axioms ThreeCube.p3_endpoint

-- ThreeCube.Cube
#print axioms ThreeCube.action_inv
#print axioms ThreeCube.action_cyc
#print axioms ThreeCube.action_conj
#print axioms ThreeCube.cost_action
#print axioms ThreeCube.Hex.word_action
#print axioms ThreeCube.Cube.faces
#print axioms ThreeCube.Cube.equators
#print axioms ThreeCube.Cube.p1
#print axioms ThreeCube.Cube.p2
#print axioms ThreeCube.Cube.p2_polynomial
#print axioms ThreeCube.Cube.p2_global
#print axioms ThreeCube.Cube.hex_realize
#print axioms ThreeCube.Cube.p3
#print axioms ThreeCube.Cube.p3_attains

-- ThreeCube.Five
#print axioms ThreeCube.Five.faces
#print axioms ThreeCube.Five.equators
#print axioms ThreeCube.Five.p1
#print axioms ThreeCube.Five.p2
#print axioms ThreeCube.Five.p2_polynomial
#print axioms ThreeCube.Five.p2_global
#print axioms ThreeCube.Five.realize_faces
#print axioms ThreeCube.Five.realize_equators
#print axioms ThreeCube.Five.p3

-- ThreeCube.Sharpness
#print axioms ThreeCube.quat_continuous
#print axioms ThreeCube.p3_continuous
#print axioms ThreeCube.p3_zero
#print axioms ThreeCube.Cube.optimal
#print axioms ThreeCube.key_optimal
#print axioms ThreeCube.amgm3_equal
#print axioms ThreeCube.Hex.equality_pairs

-- ThreeCube.Angles
#print axioms ThreeCube.Angles.example_gap
#print axioms ThreeCube.Angles.counterexample
#print axioms ThreeCube.Angles.equator_product
#print axioms ThreeCube.Angles.small_zero
#print axioms ThreeCube.Angles.below_threshold
#print axioms ThreeCube.Angles.threshold_point
